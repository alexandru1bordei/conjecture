#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
# LAKE may name the official pinned toolchain's lake by absolute path.
# The verifier invalidates stale PASS before materializing pinned packages or
# obtaining missing official mathlib cache artifacts, then rebuilds/audits all
# owned sources and replays each leaf with the stock Lean kernel checker.
exec python3 verify.py --fetch-cache
