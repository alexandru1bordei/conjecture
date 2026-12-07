# Repairs and full-manuscript additions

The original Lean repairs are documented in [previous-repairs.md](previous-repairs.md) and the exact core diff. Those source files remain preserved.

This full extension adds `GraphStructure.lean`, `Minimality.lean`, `Asymptotics.lean`, `Distances.lean`, `GenericDynamics.lean`, `Generalization.lean`, `ManuscriptDetails.lean`, and `FullManuscript.lean`, plus expanded independent and readable audits. Standard mathlib graph theory and real analysis are now pinned dependencies.

The formerly unformalized tree/degree, minimality, real-limit and arbitrary-center claims are now theorem statements with proofs. The full verifier checks every local declaration, all pinned dependency revisions, clean compilation, standard axiom use and individual stock-kernel replay. No result from the manuscript is introduced as an axiom, and no native proof oracle is used.

See [verification-scope.md](verification-scope.md) for the complete claim map and [full-formalization-journal.md](full-formalization-journal.md) for the work record. The actual final status is recorded by `verification/receipt.json` at the project root.
