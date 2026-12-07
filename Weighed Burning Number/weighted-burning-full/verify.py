#!/usr/bin/env python3
"""Cleanly compile, axiom-audit, and stock-kernel-replay this Lean project.

Only the completed run writes PASS. The recorded scope is separate from the
mechanical checks; correspondence to an external paper needs human review.
"""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / "verification"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB_PIN = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
# These are the complete transitive package pins of this mathlib revision.
DEPENDENCY_PINS = {
    "mathlib": MATHLIB_PIN,
    "plausible": "054b228ce0ac61d767c6e71ba73a24728f191b72",
    "LeanSearchClient": "4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9",
    "importGraph": "8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0",
    "proofwidgets": "2f0f3520daeac2d9310ff25b7a877a0e5cdaa203",
    "aesop": "66ff77cf0c4c898799e4b94d14db55f7a02d0c5a",
    "Qq": "ff055a2fcc835935e0ae607339b455a5f5896b4b",
    "batteries": "b4b25a3886a16daacaf6615c2eea7170a6e8f458",
    "Cli": "50810f72af7618bee62fe9800dc26e806c188703",
}
MATHLIB_URL = "https://github.com/leanprover-community/mathlib4"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXCLUDED_DIRS = {".lake", ".git", "verification", "review", "inputs", "__pycache__"}
HASH_EXCLUDED_DIRS = {".lake", ".git", "verification", "__pycache__"}
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b|debug\.skipKernelTC"
)
LAKE = os.environ.get("LAKE", "lake")
LOGS = None
COMMANDS = []


def utc_now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path, value):
    """Replace receipts atomically so readers never observe partial JSON."""
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def run(args, log_name):
    print("Running " + " ".join(str(x) for x in args), flush=True)
    args = [str(x) for x in args]
    started = utc_now()
    environment = os.environ.copy()
    # Lake supplies the reviewed workspace paths. Inherited Lean paths must
    # never make unrelated files eligible to satisfy a proof import.
    for variable in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        environment.pop(variable, None)
    environment["GIT_NO_REPLACE_OBJECTS"] = "1"
    result = subprocess.run(args, cwd=ROOT, env=environment, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (LOGS / log_name).write_text(result.stdout)
    COMMANDS.append({"arguments": args, "started_at_utc": started,
                     "exit_code": result.returncode, "log": log_name})
    if result.returncode:
        print(result.stdout[-16000:], flush=True)
        raise RuntimeError("Command exited {} (see {})".format(result.returncode, log_name))
    return result.stdout


def lean_code_only(source):
    """Remove nested comments and strings while preserving line boundaries."""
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
            out.append(" ")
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


def local_lean_files():
    paths = []
    for path in ROOT.rglob("*.lean"):
        relative = path.relative_to(ROOT)
        if not any(part in EXCLUDED_DIRS for part in relative.parts):
            if path.is_symlink():
                raise RuntimeError("Owned Lean source must not be a symlink: " + str(relative))
            paths.append(path)
    return sorted(paths)


def proof_modules():
    modules = {}
    for path in local_lean_files():
        if path.name == "OwnedAudit.lean":
            raise RuntimeError("Generated OwnedAudit.lean must be under verification/, not among source modules")
        name = ".".join(path.relative_to(ROOT).with_suffix("").parts)
        if not IDENTIFIER.fullmatch(name):
            raise RuntimeError("Unsupported Lean module filename: " + str(path))
        modules[name] = path
    if not modules:
        raise RuntimeError("No owned proof modules found")
    return modules


def source_files():
    required = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "verify.py",
                "reproduce.sh", "README.md", "verification-targets.json", "Audit.lean"]
    paths = {ROOT / name for name in required}
    # Bind all distribution inputs, source correspondence notes, and originals.
    # Historical .lean submissions in inputs/ and review/ are hashed but are
    # not mistaken for the corrected, compiled owned proof modules.
    for path in ROOT.rglob("*"):
        relative = path.relative_to(ROOT)
        if any(part in HASH_EXCLUDED_DIRS for part in relative.parts):
            continue
        if path.is_file() and path.name != ".DS_Store" and path.suffix != ".pyc":
            paths.add(path)
    for path in paths:
        if not path.is_file() or path.is_symlink():
            raise RuntimeError("Missing or symlinked verification input: " + str(path))
    return sorted(paths)


def hashes(paths):
    return {str(path.relative_to(ROOT)): sha256(path) for path in paths}


def direct_imports(path):
    code = lean_code_only(path.read_text())
    imports = []
    pattern = r"^\s*(?:(?:public|meta)\s+)?import\s+(?:all\s+)?([^\n]+)"
    for match in re.finditer(pattern, code, re.MULTILINE):
        for name in match.group(1).split():
            if not IDENTIFIER.fullmatch(name):
                raise RuntimeError("Unsupported import syntax in {}: {}".format(path.name, name))
            imports.append(name)
    return imports


def dependency_manifest():
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    if manifest.get("packagesDir") != ".lake/packages":
        raise RuntimeError("Unexpected dependency package directory")
    packages = manifest.get("packages", [])
    if not isinstance(packages, list) or any(not isinstance(p, dict) for p in packages):
        raise RuntimeError("Invalid dependency manifest")
    names = [package.get("name") for package in packages]
    if len(names) != len(set(names)) or set(names) != set(DEPENDENCY_PINS):
        raise RuntimeError("Manifest must contain exactly the nine pinned dependency packages")
    for package in packages:
        name = package["name"]
        if package.get("type") == "path" and name == "mathlib":
            if package.get("dir") != ".lake/packages/mathlib":
                raise RuntimeError("Development mathlib path must be .lake/packages/mathlib")
        elif package.get("type") == "git":
            if package.get("rev") != DEPENDENCY_PINS[name]:
                raise RuntimeError("Manifest revision differs from the reviewed pin: " + name)
            if package.get("subDir") is not None:
                raise RuntimeError("Unexpected dependency subdirectory: " + name)
            if name == "mathlib" and package.get("url", "").removesuffix(".git") != MATHLIB_URL:
                raise RuntimeError("Unexpected mathlib repository URL")
        else:
            raise RuntimeError("Unpinned dependency: " + name)
    return manifest


def dependency_checkouts():
    # Development can share a cached packages directory through a symlink.
    # Only these resolved and revision-checked trees become import roots.
    return {name: (ROOT / ".lake" / "packages" / name).resolve()
            for name in DEPENDENCY_PINS}


def check_dependencies(phase):
    dependency_manifest()
    revisions = {}
    for name, checkout in dependency_checkouts().items():
        if not checkout.is_dir() or not (checkout / ".git").exists():
            raise RuntimeError("Dependency checkout missing; run reproduce.sh: " + name)
        top = run(["git", "-C", checkout, "rev-parse", "--show-toplevel"],
                  "dependency-{}-{}-root.log".format(name, phase)).strip()
        if Path(top).resolve() != checkout:
            raise RuntimeError("Dependency is not its own Git checkout: " + name)
        revision = run(["git", "-C", checkout, "rev-parse", "HEAD"],
                       "dependency-{}-{}-revision.log".format(name, phase)).strip()
        if revision != DEPENDENCY_PINS[name]:
            raise RuntimeError("Unexpected revision for {}: expected {}, got {}".format(
                name, DEPENDENCY_PINS[name], revision))
        run(["git", "-C", checkout, "diff", "--quiet", "HEAD", "--"],
            "dependency-{}-{}-tracked-clean.log".format(name, phase))
        revisions[name] = {"revision": revision, "expected_revision": DEPENDENCY_PINS[name],
                           "tracked_tree_clean": True, "untracked_files_ignored": True,
                           "resolved_checkout": str(checkout)}
    return revisions


def checked_import_artifact(imported, sysroot, checkouts):
    relative = Path(*imported.split("."))
    bundled = sysroot / "lib" / "lean"
    artifact = (bundled / relative).with_suffix(".olean")
    if artifact.is_file() and artifact.resolve().is_relative_to(bundled.resolve()):
        return artifact
    for checkout in checkouts.values():
        source = (checkout / relative).with_suffix(".lean")
        artifact = (checkout / ".lake" / "build" / "lib" / "lean" / relative).with_suffix(".olean")
        if (source.is_file() and source.resolve().is_relative_to(checkout)
                and artifact.is_file() and artifact.resolve().is_relative_to(checkout)):
            run(["git", "-C", checkout, "ls-files", "--error-unmatch", "--",
                 relative.with_suffix(".lean")],
                "import-source-" + imported.replace(".", "-") + ".log")
            return artifact
    raise RuntimeError("Import is not resolved inside pinned Lean/dependency trees "
                       "(run reproduce.sh if the mathlib cache is missing): " + imported)


def check_lean_search_path(sysroot, checkouts, phase):
    output = run([LAKE, "env", "printenv", "LEAN_PATH"],
                 "lean-search-path-" + phase + ".log").strip()
    allowed = {(ROOT / ".lake" / "build" / "lib" / "lean").resolve(),
               (sysroot / "lib" / "lean").resolve()}
    allowed.update((checkout / ".lake" / "build" / "lib" / "lean").resolve()
                   for checkout in checkouts.values())
    paths = output.split(os.pathsep)
    resolved_paths = [(Path(path) if Path(path).is_absolute() else ROOT / path).resolve()
                      for path in paths]
    if not paths or any(not path or resolved not in allowed
                        for path, resolved in zip(paths, resolved_paths)):
        raise RuntimeError("Lake supplied an unreviewed Lean import search directory: " + output)
    return paths


def compilation_order(modules, sysroot, checkouts):
    dependencies = {}
    for module, path in modules.items():
        dependencies[module] = []
        for imported in direct_imports(path):
            if imported in modules:
                dependencies[module].append(imported)
            else:
                checked_import_artifact(imported, sysroot, checkouts)
    ordered, visiting = [], set()

    def visit(module):
        if module in ordered:
            return
        if module in visiting:
            raise RuntimeError("Local import cycle at " + module)
        visiting.add(module)
        for dependency in dependencies[module]:
            visit(dependency)
        visiting.remove(module)
        ordered.append(module)

    for module in modules:
        visit(module)
    return ordered


def validate_lake_config():
    """Accept only this package's reviewed, non-executable TOML subset.

    The small parser deliberately supports Python 3.9 without installing a
    TOML dependency. Values are JSON-compatible strings, booleans, or arrays.
    """
    section = "package"
    allowed = {"package": {"name", "version", "defaultTargets"},
               "lean_lib": {"name", "roots", "globs", "allowImportAll"},
               "require": {"name", "path", "git", "rev"}}
    tables = {"package": [{}], "lean_lib": [], "require": []}
    table = tables["package"][0]
    for raw in (ROOT / "lakefile.toml").read_text().splitlines():
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        if line in ("[[lean_lib]]", "[[require]]"):
            section = line[2:-2]
            table = {}
            tables[section].append(table)
            continue
        match = re.fullmatch(r"([A-Za-z][A-Za-z0-9_]*)\s*=\s*(.+)", line)
        if not match or match.group(1) not in allowed[section]:
            raise RuntimeError("Unexpected configuration syntax in lakefile.toml: " + line)
        key, value = match.groups()
        if key in table:
            raise RuntimeError("Duplicate configuration key in lakefile.toml: " + key)
        try:
            table[key] = json.loads(value)
        except json.JSONDecodeError as error:
            raise RuntimeError("Unsupported configuration value in lakefile.toml: " + line) from error
    if not tables["lean_lib"] or len(tables["require"]) != 1:
        raise RuntimeError("Expected owned Lean libraries and exactly one mathlib requirement")
    requirement = tables["require"][0]
    if requirement == {"name": "mathlib", "path": ".lake/packages/mathlib"}:
        return
    if (set(requirement) == {"name", "git", "rev"}
            and requirement["name"] == "mathlib"
            and isinstance(requirement["git"], str)
            and requirement["git"].removesuffix(".git") == MATHLIB_URL
            and requirement["rev"] == MATHLIB_PIN):
        return
    raise RuntimeError("mathlib must use the reviewed development path or exact official Git pin")


def owned_audit_text(modules, targets):
    # The supplied standalone proof uses legacy Lean modules. Ordinary imports
    # load their private constants too; modern `import all` cannot import them.
    imports = "".join("import {}\n".format(module) for module in modules)
    module_literals = ", ".join(json.dumps(name) for name in modules)
    target_literals = ", ".join(json.dumps(name) for name in targets)
    return imports + "import Lean\n" + '''
open Lean Elab Command
set_option maxRecDepth 100000
set_option maxHeartbeats 0

run_cmd do
  let ownedModules : Array String := #[MODULES]
  let targets : Array String := #[TARGETS]
  let env ← getEnv
  let mut count : Nat := 0
  for module in env.allImportedModuleNames do
    if ownedModules.contains module.toString then
      logInfo m!"AUDITED_IMPORT|{module}"
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let moduleName := env.allImportedModuleNames[idx.toNat]!.toString
      if ownedModules.contains moduleName then
        count := count + 1
        let axioms ← Lean.collectAxioms name
        for ax in axioms do
          unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
            throwError "Unapproved axiom {ax} in owned declaration {name}"
        let axText := String.intercalate "," (axioms.toList.map Name.toString)
        logInfo m!"OWNED_AXIOMS|{moduleName}|{name}|{axText}"
  logInfo m!"OWNED_DECLARATIONS|{count}"
  for target in targets do
    let name := target.toName
    let some info := env.find? name | throwError "Final theorem not found: {target}"
    unless info.isTheorem do
      throwError "Final target is not a theorem: {target}"
    let some idx := env.getModuleIdxFor? name | throwError "Final target has no imported provenance: {target}"
    let moduleName := env.allImportedModuleNames[idx.toNat]!.toString
    unless ownedModules.contains moduleName do
      throwError "Final target does not originate in an owned module: {target}"
    let axioms ← Lean.collectAxioms name
    let axText := String.intercalate "," (axioms.toList.map Name.toString)
    logInfo m!"TARGET_AXIOMS|{target}|{axText}"
'''.replace("MODULES", module_literals).replace("TARGETS", target_literals)


def parse_owned_audit(output, modules, targets):
    owned = re.findall(r"^OWNED_AXIOMS\|([^|\n]+)\|([^|\n]+)\|([^\n]*)$", output, re.MULTILINE)
    counts = re.findall(r"^OWNED_DECLARATIONS\|(\d+)$", output, re.MULTILINE)
    if len(counts) != 1 or int(counts[0]) != len(owned) or not owned:
        raise RuntimeError("Owned declaration audit count is missing, empty, or inconsistent")
    if len({name for _, name, _ in owned}) != len(owned):
        raise RuntimeError("Duplicate owned declaration audit records")
    imported = re.findall(r"^AUDITED_IMPORT\|([^\s]+)$", output, re.MULTILINE)
    if sorted(imported) != sorted(modules):
        raise RuntimeError("Owned module import audit is incomplete: " + repr(imported))
    target_records = re.findall(r"^TARGET_AXIOMS\|([^|\n]+)\|([^\n]*)$", output, re.MULTILINE)
    if sorted(target for target, _ in target_records) != sorted(targets):
        raise RuntimeError("Final theorem audit targets are incomplete or duplicated")
    for module, name, ax_text in owned:
        axioms = {item.strip() for item in ax_text.split(",") if item.strip()}
        if module not in modules or not axioms <= ALLOWED:
            raise RuntimeError("Unexpected owned audit record for " + name)
    reported = {}
    for target, ax_text in target_records:
        axioms = {item.strip() for item in ax_text.split(",") if item.strip()}
        if not axioms <= ALLOWED:
            raise RuntimeError("Unexpected final theorem axioms for " + target)
        reported[target] = sorted(axioms)
    return owned, reported


def main(fetch_cache=False):
    initial_hashes = hashes(source_files())
    config = json.loads((ROOT / "verification-targets.json").read_text())
    targets = config.get("targets", [])
    if config.get("status") != "READY" or not isinstance(targets, list) or not targets:
        raise RuntimeError("Final theorem targets are not READY; no PASS is claimed")
    if len(targets) != len(set(targets)) or any(not IDENTIFIER.fullmatch(t) for t in targets):
        raise RuntimeError("Invalid or duplicate final theorem targets")
    scope = config.get("scope_statement", "")
    if not isinstance(scope, str) or not scope.strip():
        raise RuntimeError("An explicit final scope_statement is required")
    if (ROOT / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise RuntimeError("Toolchain file does not match the compiler pin")
    if (ROOT / "lakefile.lean").exists():
        raise RuntimeError("Unexpected lakefile.lean; only the reviewed TOML configuration is supported")
    validate_lake_config()
    modules = proof_modules()
    if "proof_modules" in config and sorted(config["proof_modules"]) != sorted(modules):
        raise RuntimeError("Configured proof modules differ from all discovered owned modules")
    for path in local_lean_files():
        code = lean_code_only(path.read_text())
        if re.search(r"^\s*module\s*$", code, re.MULTILINE):
            raise RuntimeError("Modern module header requires a separate import-all audit: " + path.name)
        match = FORBIDDEN.search(code)
        if match:
            raise RuntimeError("Forbidden proof shortcut {} in {}".format(match.group(), path.name))
    statement_audit = lean_code_only((ROOT / "Audit.lean").read_text())
    for target in targets:
        for directive in ("#check", "#print axioms"):
            pattern = r"^\s*" + re.escape(directive + " " + target) + r"\s*$"
            if not re.search(pattern, statement_audit, re.MULTILINE):
                raise RuntimeError("Readable Audit.lean is missing {} {}".format(directive, target))
    manifest = dependency_manifest()
    # Loading the existing manifest materializes its pinned checkouts on a
    # fresh distribution, without asking Lake to choose new package revisions.
    version = run([LAKE, "env", "lean", "--version"], "lean-version.log").strip()
    if "version 4.36.0," not in version or "commit " + LEAN_COMMIT not in version:
        raise RuntimeError("Unexpected Lean version/commit: " + version)
    prefix_text = run([LAKE, "env", "lean", "--print-prefix"], "lean-prefix.log").strip()
    sysroot = Path(prefix_text).resolve()
    compiler = sysroot / "bin" / "lean"
    checker = sysroot / "bin" / "leanchecker"
    if not compiler.is_file() or not checker.is_file():
        raise RuntimeError("Pinned Lean distribution is missing lean or stock leanchecker")
    compiler_hashes = {"lean": sha256(compiler), "leanchecker": sha256(checker)}
    dependency_revisions = check_dependencies("before")
    if fetch_cache:
        # Official mathlib cache get is idempotent: existing artifacts are
        # reused and missing cache files are fetched only after pin checks.
        run([LAKE, "exe", "cache", "get"], "mathlib-cache.log")
        if check_dependencies("after-cache") != dependency_revisions:
            raise RuntimeError("Dependency revisions changed while fetching the cache")
    checkouts = dependency_checkouts()
    search_path = check_lean_search_path(sysroot, checkouts, "before")
    ordered = compilation_order(modules, sysroot, checkouts)
    build = ROOT / ".lake" / "build"
    if (ROOT / ".lake").is_symlink() or build.is_symlink():
        raise RuntimeError("Refusing to clean a symlinked build directory")
    if build.exists():
        shutil.rmtree(build)
    libdir = build / "lib" / "lean"
    libdir.mkdir(parents=True)
    for module in ordered:
        artifact = libdir.joinpath(*module.split(".")).with_suffix(".olean")
        artifact.parent.mkdir(parents=True, exist_ok=True)
        run([LAKE, "env", compiler, "-o", artifact, modules[module]],
            "build-" + module.replace(".", "-") + ".log")
        if not artifact.is_file():
            raise RuntimeError("Clean source compilation did not produce " + str(artifact))
    run([LAKE, "env", compiler, "Audit.lean"], "statement-audit.log")
    independent = ROOT / "IndependentAudit.lean"
    if independent.is_file():
        run([LAKE, "env", compiler, independent.name], "independent-audit.log")
    audit_path = RESULTS / "OwnedAudit.lean"
    audit_path.write_text(owned_audit_text(ordered, targets))
    audit_output = run([LAKE, "env", compiler, audit_path], "owned-axiom-audit.log")
    owned, reported = parse_owned_audit(audit_output, list(modules), targets)
    module_counts = {module: sum(m == module for m, _, _ in owned) for module in modules}
    prefix_umbrellas = [module for module in modules
                        if any(other.startswith(module + ".") for other in modules)]
    if any(module_counts[module] != 0 for module in prefix_umbrellas):
        raise RuntimeError("A nonleaf prefix module has declarations; split it before stock kernel replay")
    replayed, selections = [], {}
    for module in ordered:
        if module in prefix_umbrellas:
            continue
        output = run([LAKE, "env", checker, "--verbose", module],
                     "kernel-" + module.replace(".", "-") + ".log")
        selected = re.findall(r"^replaying ([^\s]+)\s*$", output, re.MULTILINE)
        if selected != [module]:
            raise RuntimeError("Unexpected stock checker selection for {}: {}".format(module, selected))
        selections[module] = selected
        replayed.append(module)
    if not replayed:
        raise RuntimeError("No proof module was kernel-replayed")
    if dependency_manifest() != manifest:
        raise RuntimeError("Dependency manifest changed during verification")
    if check_dependencies("after") != dependency_revisions:
        raise RuntimeError("Dependency revisions or tracked trees changed during verification")
    if check_lean_search_path(sysroot, checkouts, "after") != search_path:
        raise RuntimeError("Lean import search path changed during verification")
    final_hashes = hashes(source_files())
    if final_hashes != initial_hashes:
        raise RuntimeError("Source/configuration changed during verification; rerun after edits finish")
    if {"lean": sha256(compiler), "leanchecker": sha256(checker)} != compiler_hashes:
        raise RuntimeError("Compiler/checker binary changed during verification")
    final_hashes[str(audit_path.relative_to(ROOT))] = sha256(audit_path)
    write_json(RESULTS / "sha256.json", final_hashes)
    return {
        "status": "PASS", "verified_at_utc": utc_now(), "lean": version,
        "lean_toolchain_pin": TOOLCHAIN, "lean_commit_pin": LEAN_COMMIT,
        "compiler_binary_hashes": compiler_hashes,
        "mathlib_revision": MATHLIB_PIN, "dependency_integrity": dependency_revisions,
        "external_dependencies": sorted(dependency_revisions),
        "dependency_revisions_and_tracked_trees_checked_before_and_after": True,
        "mathlib_cache_requested": fetch_cache, "lean_import_search_path": search_path,
        "clean_owned_source_rebuild": True, "compiled_modules": ordered,
        "build_exit_codes": [0] * len(ordered), "statement_audit_exit_code": 0,
        "independent_statement_audit_exit_code": 0 if independent.is_file() else None,
        "owned_axiom_audit_exit_code": 0, "owned_declarations_audited": len(owned),
        "owned_declaration_counts_by_module": module_counts,
        "targets": reported, "allowed_axioms": sorted(ALLOWED),
        "kernel_replayed_modules": replayed, "kernel_replay_selections": selections,
        "kernel_replay_exit_codes": [0] * len(replayed),
        "checker_invocations": len(replayed), "max_parallel_checker_processes": 1,
        "max_internal_module_tasks_scheduled": 1,
        "import_only_prefix_modules_with_zero_declarations": prefix_umbrellas,
        "source_unchanged_during_verification": True,
        "source_hashes": "sha256.json", "forbidden_proof_shortcuts_found": [],
        "scope_statement": scope, "excluded_claims": config.get("excluded_claims", []),
        "logs": "logs.zip",
        "limits": "Formal targets only; no claim of worldwide priority or external peer review."
    }


def terminated(signum, _frame):
    raise KeyboardInterrupt("Received signal {}".format(signum))


def cli():
    global LOGS
    if sys.argv[1:] not in ([], ["--fetch-cache"]):
        print("Usage: verify.py [--fetch-cache]", file=sys.stderr)
        return 2
    fetch_cache = sys.argv[1:] == ["--fetch-cache"]
    RESULTS.mkdir(exist_ok=True)
    receipt = RESULTS / "receipt.json"
    write_json(receipt, {"status": "RUNNING", "started_at_utc": utc_now()})
    signal.signal(signal.SIGTERM, terminated)
    LOGS = Path(tempfile.mkdtemp(prefix=".logs-", dir=RESULTS))
    result = None
    error = None
    try:
        result = main(fetch_cache=fetch_cache)
    except (Exception, KeyboardInterrupt) as caught:
        error = caught
        result = {"status": "FAIL", "failed_at_utc": utc_now(), "error": str(caught),
                  "logs": "logs.zip"}
        (LOGS / "failure.txt").write_text(type(caught).__name__ + ": " + str(caught) + "\n")
    try:
        write_json(LOGS / "commands.json", COMMANDS)
        temporary = RESULTS / "logs.zip.tmp"
        with zipfile.ZipFile(temporary, "w", compression=zipfile.ZIP_DEFLATED) as archive:
            for path in sorted(LOGS.iterdir()):
                archive.write(path, path.name)
        temporary.replace(RESULTS / "logs.zip")
        result["logs_sha256"] = sha256(RESULTS / "logs.zip")
        shutil.rmtree(LOGS)
    except (Exception, KeyboardInterrupt) as caught:
        error = caught
        result = {"status": "FAIL", "failed_at_utc": utc_now(),
                  "error": "Could not finalize verification logs: " + str(caught)}
    write_json(receipt, result)
    if error is not None:
        print("Verification failed: " + str(error), file=sys.stderr, flush=True)
        return 1
    print(json.dumps({"status": result["status"],
                      "owned_declarations_audited": result["owned_declarations_audited"],
                      "kernel_replayed_modules": len(result["kernel_replayed_modules"])}), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(cli())
