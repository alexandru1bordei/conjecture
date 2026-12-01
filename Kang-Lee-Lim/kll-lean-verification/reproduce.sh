#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
# With the portable pinned lakefile, Lake obtains exactly the recorded revision.
lake update
lake exe cache get
python3 verify.py
