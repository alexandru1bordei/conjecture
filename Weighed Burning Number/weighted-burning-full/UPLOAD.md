# GitHub upload

Extract `weighted-burning-full.zip` and upload the `weighted-burning-full` folder.
Keep `verification/logs.zip` compressed. The clean distribution is under 100 files.
Start with `README.md`; the original PDF is `review/original-manuscript.pdf`.

This is the full-manuscript extension of the earlier `weighted-burning-lean`
package. It includes the newly formalized graph structure, minimality, real
asymptotics and arbitrary-center results. Do not mix files from the two versions.
Run `bash reproduce.sh` in the project folder to repeat the checks with the pinned
Lean and mathlib versions. Do not upload the generated `.lake` cache.
