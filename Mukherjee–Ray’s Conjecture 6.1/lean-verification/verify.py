#!/usr/bin/env python3
"""Rebuild the proof, audit its axioms, and replay each local module in Lean's kernel."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parent
LOGS = ROOT / "verification"
LOGS.mkdir(exist_ok=True)

def run(args, name):
    result = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    (LOGS / name).write_text(result.stdout)
    if result.returncode:
        print(result.stdout[-12000:])
        raise SystemExit(f"{args!r} exited {result.returncode}")
    return result.stdout

version = run(["lake", "env", "lean", "--version"], "lean-version.log").strip()
if "version 4.36.0," not in version:
    raise SystemExit(f"Unexpected Lean version: {version}")

run(["lake", "build"], "build.log")
audit = run(["lake", "env", "lean", "Audit.lean"], "axiom-audit.log")
run(["lake", "env", "lean", "IndependentAudit.lean"], "independent-audit.log")

targets = ["TreeForcing.verified_graph_conjecture",
           "TreeForcing.verified_eventual_graph_conjecture",
           "TreeForcing.verified_tree_no_greatest"]
allowed = {"propext", "Classical.choice", "Quot.sound"}
axioms = {}
for target in targets:
    match = re.search(re.escape("'" + target + "' depends on axioms: [") + r"([^\]]*)\]", audit)
    if not match:
        raise SystemExit(f"Missing axiom report for {target}")
    used = {x.strip() for x in match.group(1).split(",") if x.strip()}
    if used != allowed:
        raise SystemExit(f"Unexpected axioms for {target}: {used}")
    axioms[target] = sorted(used)

# Each name identifies one module. Two worker processes bound memory use.
modules = [".".join(path.relative_to(ROOT).with_suffix("").parts)
           for path in sorted((ROOT / "TreeForcing").glob("*.lean"))]
def replay(module):
    print(f"Replaying {module}", flush=True)
    run(["lake", "env", "leanchecker", "--verbose", module],
        "kernel-" + module.replace(".", "-") + ".log")
    return module

with ThreadPoolExecutor(max_workers=2) as pool:
    replayed = list(pool.map(replay, modules))

files = [ROOT / "TreeForcing.lean", ROOT / "Audit.lean", ROOT / "IndependentAudit.lean",
         ROOT / "lean-toolchain", ROOT / "lakefile.lean", ROOT / "lake-manifest.json",
         ROOT / "verify.py", ROOT / "reproduce.sh", ROOT / "README.txt"]
files += sorted((ROOT / "TreeForcing").glob("*.lean"))
hashes = {str(path.relative_to(ROOT)): hashlib.sha256(path.read_bytes()).hexdigest()
          for path in files}
(LOGS / "sha256.json").write_text(json.dumps(hashes, indent=2) + "\n")
receipt = {
    "status": "PASS",
    "verified_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "lean": version,
    "mathlib_revision": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
    "build_exit_code": 0,
    "audit_exit_code": 0,
    "independent_statement_audit_exit_code": 0,
    "axioms": axioms,
    "kernel_replayed_modules": replayed,
    "kernel_replay_exit_codes": [0] * len(replayed),
    "maximum_parallel_kernel_replays": 2,
    "scope": "All actual finite simple trees, all p >= 5, all n >= 2*p+1",
    "remaining_formal_proof_gaps": []
}
(LOGS / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({"status": "PASS", "kernel_replayed_modules": len(replayed)}))
