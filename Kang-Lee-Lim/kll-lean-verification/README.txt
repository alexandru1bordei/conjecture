KANG--LEE--LIM DISK CONJECTURE: LEAN VERIFICATION PROJECT

Target
The current unpunctured-disk single-lamination Conjecture1 in
Kang, Lee and Lim, arXiv:2508.04396v4 (19 November 2026).
https://arxiv.org/html/2508.04396v4

Final public declarations
  KLL.kang_lee_lim_conjecture
  KLL.kang_lee_lim_conjecture_maximalNoncrossing
  KLL.source_cluster_polynomial_logConcavity

Conjecture.lean proves existence and uniqueness of the source coefficient
polynomial, with natural coefficients, log-concavity, and strictly negative
real zeros. The result covers every polygon size, every maximal noncrossing
triangulation, every single-curve interval cut, and every target chord.
The starting endpoint is the first vertex in the cyclic listing, rather
than a restriction on the source arcs. See formal-scope-review.txt for the
precise correspondence with the cited definitions and its representation
conventions.

Pinned dependencies
  Lean4.36.0
  mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
All other dependency revisions are locked in lake-manifest.json.

Reproduction
Install the official elan/lake toolchain, git, and Python3, then run:
  bash reproduce.sh
The portable distribution uses a git-pinned lakefile and manifest. The
development workspace uses the identical mathlib revision through a local
path. Both forms are checked against the actual dependency git revisions.

What verify.py does
  * Requires a nonempty final theorem target list.
  * Checks the exact revisions and clean tracked trees of ALL dependency
    checkouts before and after verification; untracked cache is ignored.
  * Scans all owned proof sources for admitted proofs, new axioms,
    native_decide, unsafe implementation shortcuts, and kernel bypasses.
  * Deletes only this package's generated KLL build artifacts, preserving
    dependency caches, and rebuilds EVERY local KLL module from source.
  * Executes Audit.lean and IndependentAudit.lean, which expose the final
    quantified statements and the literal source mutation definitions.
  * Audits the transitive axioms of EVERY declaration originating in a
    KLL module, including private definitions and generated declarations.
    The only permitted axioms are propext, Classical.choice and Quot.sound.
  * Replays each of the 25 local proof modules with stock leanchecker
    --verbose, one checker process at a time. Each verbose log must name
    exactly its requested module, so only one internal replay task is
    scheduled per invocation. The import-only KLL umbrella is still built,
    import-audited and hashed; its zero owned declarations are checked
    explicitly before omitting its redundant prefix-wide kernel replay.
  * Checks that no source/configuration file changed during the run.
  * Writes exact source hashes, dependency records, full logs and a JSON
    verification receipt under verification/.

A PASS receipt is generated only after every step completes successfully.
A failed or interrupted rerun overwrites any earlier receipt with FAIL.
Read verification/receipt.json for the actual current status; this guide
is not a substitute for a completed run.

Important module groups
  Geometry, MaximalTriangulation: actual finite polygon triangulations,
    arbitrary maximal noncrossing chord sets, and derived crossing strips.
  Ptolemy, Plucker, Exchange: exact normalized expansions, a constructed
    coherent global determinant model, and the local geometric exchange.
  Flips, Flippable, SurfaceMatrix, SurfacePatch, SurfacePrincipal:
    every actual diagonal flip and its full principal matrix mutation.
  SurfaceFrozen, SurfaceFrozenMutation, SurfaceIntegral, IntegerMutation:
    the actual frozen row, its exact FZ evolution, and integrality on every
    mutable column. Supplementary boundary columns are not made mutable.
  ClusterSeeds, ClusterPaths, BoundarySpecialization: original finite FZ
    exchange products, every allowed mutable direction, all finite paths,
    and formal removal of boundary factors whose values stay one.
  RealRoots, Newton, NaturalCoeffs, Verified, Conjecture:
    real-rootedness, log-concavity, integral coefficient certificates, and
    the closed source-level conjecture.

Limits
Kernel checking establishes the formal declarations, not worldwide
priority or external human peer review. The formalized geometric domain
is the standard combinatorial model of a marked disk as a cyclic polygon,
with arcs as chords and one lamination as one unit cut. No independent
Lean type of topological Riemann surfaces is introduced. The specialized
cluster polynomial is identified uniquely by exact FZ evaluation at all
positive real values of its single frozen variable; it is not assumed
as an extra premise or defined by a numerical sample.
