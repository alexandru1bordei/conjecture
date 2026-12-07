# Full Lean formalization of the weighted-burning counterexample manuscript

This project formalizes the mathematical results of [the supplied three-page PDF](review/original-manuscript.pdf), *A Counterexample to the Vertex-Weighted Graph Burning Conjecture*. The target is Conjecture 3.3 of Abdoli Masinan, Ataiy, Mehrabiun and Rahmani, [arXiv:2612.02839v1](https://arxiv.org/html/2612.02839v1).

The connected 20-vertex graph with uniform weight 5 has burning number **11**, while the proposed real ceiling-square-root bound is **10**. The project proves this counterexample, the infinite family, unbounded additive gaps, tree and degree claims, minimality within the displayed uniform family, the real asymptotic separation, and the arbitrary-connected-center generalization. It also checks the PDF's explicit ball, source, radius and polynomial calculations.

The original manuscript is included unchanged. The previous package verified the central disproof and integer families; this extended project supplies the remaining proofs. In particular, **minimality within the family and the real asymptotic claims are now formalized**.

## Main public result

`VertexWeightedBurning.Manuscript.full_manuscript` constructs a closed `Manuscript.Certificate`. Its fields expose the definitions and conclusions at their actual universal scope, with no manuscript result supplied as a hypothesis. The structural graph and the finite weighted graph instance are proved to be identical.

`VertexWeightedBurning.Manuscript.real_ceiling_conjecture_false` refutes the universally quantified conjecture using the **real square root, its natural-number ceiling, and a legal activation process on arbitrary finite positive-weighted graphs**. The covering model is proved equivalent to that legal process. Its correspondence is no longer restricted to the counterexample family.

`VertexWeightedBurning.Manuscript.t4_real_counterexample` gives the displayed values 11 and 10 directly.

## Claim map

| Manuscript content | Lean module |
| --- | --- |
| Weighted-walk minimum, ordinary graph distance, uniform-distance scaling and floor-radius equation (2), exact real ceiling | `Distances.lean` |
| Generic legal source calendars, delayed activation and distance-ball cover equation (1) | `GenericDynamics.lean` |
| Vertex and noncenter counts, edge count, connectedness, tree property, exact degrees, maximum degree and Lemma 4 | `GraphStructure.lean` |
| Theorem 5's counting lower bound and the concrete 11-round walk witness | `Counterexample.lean` |
| Minimum burning number, exact counterexample data, infinite and unbounded integer gaps | `FormalConsequences.lean` |
| Corollary 6's minimality, over all positive uniform weights on smaller family members | `Minimality.lean` |
| Corollary 7's real liminf bound, the constant `4/sqrt(15)>1`, weight/order limit `4/15`, and failure of unrestricted asymptotic bounds | `Asymptotics.lean` |
| Remark 8's arbitrary connected center graphs, including star and clique instances | `Generalization.lean` |
| Exact listed 12-vertex ball, source list, radius table, shortest-distance cover, polynomial identities and rounding to 1.0328 | `ManuscriptDetails.lean` |
| Closed assembly, literal real-ceiling conjecture and exact example | `FullManuscript.lean` |

See [the detailed scope ledger](review/verification-scope.md) for the precise translation of the PDF's statements and [the coverage audit](review/full-manuscript-coverage-audit.md). Historical pre-extension reports are retained under `review/`; their lists of then-unformalized claims are superseded by this project and its current receipt.

The manuscript's minimality claim is **within this uniform family**, not among all graphs. Its cited external article's full positive asymptotic theorem is not reproduced: the manuscript's assertion that its hypothesis cannot simply be omitted is proved directly using the explicit family. Bibliographic dates, authorship and worldwide priority are not formal theorem claims.

## Reproduce

Install the official elan/Lake toolchain, git and Python 3.9 or newer. In this folder run:

```sh
bash reproduce.sh
```

An existing official installation can be selected with:

```sh
LAKE=/absolute/path/to/lean-4.36.0/bin/lake bash reproduce.sh
```

Pinned dependencies:

- **Lean 4.36.0**, official commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- **mathlib** commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- All eight transitive package revisions are locked in `lake-manifest.json` and checked individually.

The real-analysis and graph-theory extensions use mathlib. This full project therefore has external Lean dependencies; the previous smaller counterexample-only project did not. The `.lake` cache is downloaded or regenerated locally and is not part of the upload.

## Mechanical verification

Read **`verification/receipt.json`** for the actual result. This README does not substitute for a completed run.

The verifier:

1. Invalidates any old receipt before materializing dependencies, fetching caches or checking proofs.
2. Checks the exact official compiler and stock-checker binaries and the revisions and clean tracked trees of all nine package checkouts.
3. Restricts imports to this project, the pinned official toolchain and the checked dependency trees.
4. Scans owned proof sources for admissions, custom axioms, native proof oracles and known kernel bypass syntax.
5. Deletes local proof build artifacts and compiles every current Lean module in import order, including the statement and independent audits.
6. Audits transitive axiom use for **every owned declaration**, including private/generated declarations, and verifies that each configured final target is an owned theorem. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
7. Replays the compiled local modules with stock `leanchecker`, sequentially, requiring each leaf-module invocation to select exactly its intended module.
8. Rechecks source, configuration, dependency and compiler integrity, then saves full compressed logs, source hashes and a final receipt.

A complete success writes `PASS`. Failed checks or caught interruptions write `FAIL`; abrupt termination may leave `RUNNING`. Neither `FAIL` nor `RUNNING` is successful verification. Stock `leanchecker` reuses Lean's kernel; it is not an independent external proof assistant. Formal checking does not certify historical priority or external human peer review.

## Upload

The clean folder is kept below GitHub's 100-file browser-upload limit. Upload it with **`verification/logs.zip` still compressed**. The archive contains all final verification logs. Do not upload `.lake/`, temporary build products or dependency checkouts.

The original submitted Lean text did not compile unchanged on the pinned toolchain. Its original bytes and failed compilation output are preserved in `review/`; the current `.lean` sources contain the repairs and extensions. Historical inputs are hashed as data and are not compiled as the current proof.
