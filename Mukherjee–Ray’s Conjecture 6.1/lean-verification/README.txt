LEAN VERIFICATION OF THE TREE CONJECTURE

The complete proposed proof of Mukherjee-Ray Conjecture 6.1 in
arXiv:2611.10985v2 is formalized here. The main theorem covers every
p >= 5 and every n >= 2*p+1, on actual finite simple trees.

Main declaration:
  TreeForcing.verified_tree_no_greatest
File:
  TreeForcing/Main.lean

Equivalent strict improvement theorem:
  TreeForcing.verified_graph_conjecture
For each candidate tree it constructs another tree of the same order and
leaf count, with a strictly larger connected forcing coefficient.

The eventual source conjecture follows as:
  TreeForcing.verified_eventual_graph_conjecture

SEMANTICS
graphCoefficient counts actual finite vertex subsets of each size.
ConnectedForcing requires the induced graph on the initial subset to be
connected and its ordinary zero forcing closure to contain all vertices.
Black is that least inductive closure: a colored source colors a neighbor
when all of its other neighbors are colored. graphLeafCount counts actual
vertices with exactly one neighbor.

The arbitrary tree decomposition is proved, rather than assumed:
  TreeForcing.exists_armEncoding_of_branch
The proof constructs coordinates from the branch span and the connected
components outside it, proves those components are paths, and constructs
an actual graph isomorphism. GraphEncoding derives the exact coefficient
and leaf count correspondence. GraphRealization and GraphWitnesses supply
the balanced star and double branch comparison trees as actual graphs.

ENVIRONMENT
Lean: 4.36.0
mathlib: fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (tag v4.36.0)
Dependencies are pinned in lake-manifest.json.

REPRODUCTION
Install the official Lean toolchain manager elan, with lake on PATH:
  https://github.com/leanprover/elan
Then run from this directory:
  bash reproduce.sh

The script obtains the pinned dependency cache, rebuilds the local sources,
compiles two statement/axiom audits, and runs Lean's leanchecker on every
local proof module with at most two concurrent checker processes. Python 3
is needed for the audit driver.
The dependency/toolchain downloads are substantially larger than this
source archive; compiled dependencies are not bundled here.

VERIFICATION RECORD
verification/receipt.json records the exact result and environment.
verification/build.log records the build.
verification/axiom-audit.log prints the closed theorem and definitions.
verification/independent-audit.log re-expresses the full statement directly.
verification/kernel-*.log records a kernel replay of every local module.
verification/sha256.json identifies all source and configuration files.

The final theorems use only these standard foundational axioms:
  propext
  Classical.choice
  Quot.sound
They use no sorryAx or additional mathematical axioms. The intermediate
graph_conjecture_of_encodings is explicitly a conditional reduction;
Main.lean discharges its structural hypothesis with the proved canonical
encoding. There is no encoding hypothesis in the final theorem.

REVIEW AND PRIORITY
The proof and its formal statement were reviewed by separate AI agents.
This is not a claim of external human peer review or worldwide priority.
The original literature search was performed on 28 November 2026; the
source's latest revision located was 25 November 2026 and still posed the
conjecture. The accompanying manuscript documents that search and proof.
