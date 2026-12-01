#!/usr/bin/env python3
"""Rebuild, audit every owned declaration, and kernel-replay every KLL module.

A PASS receipt is written only after all checks complete and source hashes
are unchanged. Mathematical interpretation of the final statement remains
separate from the mechanical kernel/axiom checks documented here.
"""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import subprocess
import shutil
import sys

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / "verification"
PIN = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
LAKE = os.environ.get("LAKE", "lake")


def utc_now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def run(args, name):
    print("Running " + " ".join(str(x) for x in args), flush=True)
    result = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    (LOGS / name).write_text(result.stdout)
    if result.returncode:
        print(result.stdout[-16000:], flush=True)
        raise RuntimeError("{} exited {}".format(args, result.returncode))
    return result.stdout


def lean_code_only(source):
    """Remove nested Lean comments and string contents before shortcut scanning."""
    out = []
    i, depth, in_string = 0, 0, False
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif in_string:
            if source[i] == "\\":
                i += 2
            elif source[i] == '"':
                in_string = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif source.startswith("/-", i):
            depth = 1
            i += 2
        elif source.startswith("--", i):
            j = source.find("\n", i)
            i = len(source) if j < 0 else j
        elif source[i] == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(source[i])
            i += 1
    if depth or in_string:
        raise RuntimeError("Unterminated Lean comment/string in source scan")
    return "".join(out)


def source_files():
    fixed = ["KLL.lean", "Audit.lean", "IndependentAudit.lean", "lean-toolchain",
             "lake-manifest.json", "verify.py", "reproduce.sh", "README.txt",
             "verification-targets.json"]
    fixed += [name for name in ("lakefile.lean", "lakefile.toml", "formal-scope-review.txt")
              if (ROOT / name).is_file()]
    return [ROOT / name for name in fixed] + sorted((ROOT / "KLL").rglob("*.lean"))


def hashes(paths):
    return {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in paths}


def write_owned_audit(modules):
    path = ROOT / "OwnedAudit.lean"
    imports = "".join("import {}\n".format(module) for module in modules)
    path.write_text(imports + '''
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : Array String := #[]
  for module in env.allImportedModuleNames do
    let moduleName := module.toString
    if moduleName == "KLL" || moduleName.startsWith "KLL." then
      logInfo m!"AUDITED_IMPORT|{moduleName}"
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.allImportedModuleNames[idx.toNat]!.toString
      if moduleName == "KLL" || moduleName.startsWith "KLL." then
        count := count + 1
        if !modules.contains moduleName then
          modules := modules.push moduleName
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
            throwError "Unapproved axiom {ax} in owned declaration {name}"
        let axText := String.intercalate "," (axioms.toList.map Name.toString)
        logInfo m!"OWNED_AXIOMS|{moduleName}|{name}|{axText}"
  logInfo m!"OWNED_DECLARATIONS|{count}"
  for moduleName in modules do
    logInfo m!"OWNED_MODULE|{moduleName}"
''')
    return path



def check_dependencies(phase):
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    revisions = {}
    for package in manifest["packages"]:
        name = package["name"]
        if package["type"] == "git":
            expected = package["rev"]
        elif package["type"] == "path" and name == "mathlib":
            expected = PIN
        else:
            raise RuntimeError("Unpinned dependency: " + name)
        checkout = ROOT / ".lake" / "packages" / name
        revision = run(["git", "-C", str(checkout), "rev-parse", "HEAD"],
                       "dependency-{}-{}-revision.log".format(name, phase)).strip()
        if revision != expected:
            raise RuntimeError("Unexpected revision for {}: expected {}, got {}".format(name, expected, revision))
        run(["git", "-C", str(checkout), "diff", "--quiet", "HEAD", "--"],
            "dependency-{}-{}-tracked-clean.log".format(name, phase))
        revisions[name] = {"revision": revision, "expected_revision": expected,
                           "tracked_tree_clean": True, "untracked_files_ignored": True}
    if "mathlib" not in revisions or revisions["mathlib"]["revision"] != PIN:
        raise RuntimeError("Pinned mathlib checkout missing")
    return revisions


def clean_owned_build_artifacts():
    # Remove only generated artifacts of this package; retain cached dependencies.
    for relative in (".lake/build/lib/lean", ".lake/build/ir"):
        directory = ROOT / relative
        for artifact in [directory / "KLL"] + list(directory.glob("KLL.*")):
            if artifact.is_symlink() or artifact.is_file():
                artifact.unlink()
            elif artifact.is_dir():
                shutil.rmtree(artifact)


def main():
    config_path = ROOT / "verification-targets.json"
    config = json.loads(config_path.read_text())
    targets = config.get("targets", [])
    if config.get("status") != "READY" or not targets:
        raise RuntimeError("Final theorem targets are not ready; no verification PASS is claimed")
    for name in ("Audit.lean", "IndependentAudit.lean", "KLL.lean", "README.txt"):
        if not (ROOT / name).is_file():
            raise RuntimeError("Required verification input is missing: " + name)
    modules = ["KLL"] + [".".join(path.relative_to(ROOT).with_suffix("").parts)
               for path in sorted((ROOT / "KLL").rglob("*.lean"))]
    if not modules:
        raise RuntimeError("No owned KLL proof modules found")
    initial_hashes = hashes(source_files())
    forbidden = re.compile(r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b|debug\.skipKernelTC")
    lean_sources = [ROOT / "KLL.lean", ROOT / "Audit.lean", ROOT / "IndependentAudit.lean"]
    lean_sources += sorted((ROOT / "KLL").rglob("*.lean"))
    for path in lean_sources:
        code = lean_code_only(path.read_text())
        match = forbidden.search(code)
        if match:
            raise RuntimeError("Forbidden proof shortcut {} in {}".format(match.group(), path))
    version = run([LAKE, "env", "lean", "--version"], "lean-version.log").strip()
    if "version 4.36.0," not in version:
        raise RuntimeError("Unexpected Lean version: " + version)
    dependency_revisions = check_dependencies("before")
    revision = dependency_revisions["mathlib"]["revision"]
    clean_owned_build_artifacts()
    run([LAKE, "build"] + modules, "build.log")
    audit = run([LAKE, "env", "lean", "Audit.lean"], "axiom-audit.log")
    run([LAKE, "env", "lean", "IndependentAudit.lean"], "independent-audit.log")
    reported_axioms = {}
    for target in targets:
        pattern = re.escape("'" + target + "' depends on axioms: [") + r"([^\]]*)\]"
        match = re.search(pattern, audit)
        if not match:
            no_axioms = "'{}' does not depend on any axioms".format(target)
            if no_axioms not in audit:
                raise RuntimeError("Missing final axiom report for " + target)
            used = set()
        else:
            used = {x.strip() for x in match.group(1).split(",") if x.strip()}
        if not used <= ALLOWED:
            raise RuntimeError("Unexpected axioms for {}: {}".format(target, used))
        reported_axioms[target] = sorted(used)
    owned_path = write_owned_audit(modules)
    owned = run([LAKE, "env", "lean", owned_path.name], "owned-axiom-audit.log")
    owned_names = re.findall(r"OWNED_AXIOMS\|([^|\n]+)\|([^|\n]+)\|([^\n]*)", owned)
    counts = re.findall(r"OWNED_DECLARATIONS\|(\d+)", owned)
    if not counts or int(counts[-1]) != len(owned_names):
        raise RuntimeError("Owned-declaration axiom audit count is incomplete")
    owned_modules = set(re.findall(r"AUDITED_IMPORT\|([^\s]+)", owned))
    if not set(modules) <= owned_modules:
        raise RuntimeError("Uncovered owned modules: " + repr(sorted(set(modules) - owned_modules)))
    # Stock leanchecker selects descendants of a module-name prefix.  The
    # import-only umbrella would therefore schedule all KLL modules together.
    import_only = ["KLL"]
    if any(module in import_only for module, _, _ in owned_names):
        raise RuntimeError("The umbrella has declarations and cannot be skipped")
    kernel_targets = [module for module in modules if module not in import_only]
    for module in kernel_targets:
        if any(other != module and other.startswith(module + ".") for other in modules):
            raise RuntimeError("Kernel replay selector is not a leaf module: " + module)
    replayed = []
    replay_selections = {}
    for module in kernel_targets:
        replay_log = run([LAKE, "env", "leanchecker", "--verbose", module],
                         "kernel-" + module.replace(".", "-") + ".log")
        selected = re.findall(r"^replaying ([^\s]+)\s*$", replay_log, re.MULTILINE)
        if selected != [module]:
            raise RuntimeError("Unexpected kernel replay selection for {}: {}".format(module, selected))
        replay_selections[module] = selected
        replayed.append(module)
    final_dependencies = check_dependencies("after")
    if final_dependencies != dependency_revisions:
        raise RuntimeError("Dependency revisions changed during verification")
    final_hashes = hashes(source_files())
    if final_hashes != initial_hashes:
        raise RuntimeError("Source changed during verification; rerun after edits finish")
    final_hashes[owned_path.name] = hashlib.sha256(owned_path.read_bytes()).hexdigest()
    (LOGS / "sha256.json").write_text(json.dumps(final_hashes, indent=2, sort_keys=True) + "\n")
    receipt = {
        "status": "PASS", "verified_at_utc": utc_now(), "lean": version,
        "mathlib_revision": revision, "dependency_integrity": dependency_revisions,
        "clean_owned_source_rebuild": True, "build_exit_code": 0, "audit_exit_code": 0,
        "independent_statement_audit_exit_code": 0, "owned_axiom_audit_exit_code": 0,
        "owned_declarations_audited": len(owned_names), "axioms": reported_axioms,
        "allowed_axioms": sorted(ALLOWED), "kernel_replayed_modules": replayed,
        "kernel_replay_exit_codes": [0] * len(replayed),
        "kernel_replay_selections": replay_selections,
        "checker_invocations": len(replayed),
        "max_parallel_checker_processes": 1,
        "max_internal_module_tasks_scheduled": 1,
        "import_only_module_no_declarations": import_only,
        "source_unchanged_during_verification": True,
        "source_hashes": "sha256.json", "forbidden_proof_shortcuts_found": [],
        "scope_statement": config.get("scope_statement", ""),
        "scope_review_document": "formal-scope-review.txt" if (ROOT / "formal-scope-review.txt").exists() else None,
        "limits": "Kernel verification does not certify worldwide priority or external peer review."
    }
    return receipt


if __name__ == "__main__":
    LOGS.mkdir(exist_ok=True)
    receipt_path = LOGS / "receipt.json"
    receipt_path.write_text(json.dumps({"status": "RUNNING", "started_at_utc": utc_now()}, indent=2) + "\n")
    try:
        result = main()
    except (Exception, KeyboardInterrupt) as error:
        receipt_path.write_text(json.dumps({"status": "FAIL", "failed_at_utc": utc_now(),
                                            "error": str(error)}, indent=2) + "\n")
        print("Verification failed: " + str(error), file=sys.stderr, flush=True)
        raise SystemExit(1)
    receipt_path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"],
                      "owned_declarations_audited": result["owned_declarations_audited"],
                      "kernel_replayed_modules": len(result["kernel_replayed_modules"])}), flush=True)
