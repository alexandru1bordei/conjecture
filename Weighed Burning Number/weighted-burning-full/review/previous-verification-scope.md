# Verification scope

The target is Conjecture 3.3 of Abdoli Masinan, Ataiy, Mehrabiun and Rahmani,
*Vertex-Weighted Graph Burning: Bounds and Algorithms*,
[arXiv:2612.02839v1](https://arxiv.org/html/2612.02839v1).
It proposes `b_w(G) <= ceil(sqrt(n*w_max))` for every connected finite
simple graph with positive integer vertex transmission delays.

## Results formalized in the corrected project

| Claim | Formal evidence |
| --- | --- |
| A simple connected finite graph with exactly `5*m` vertices and constant maximum weight `w` | `FiniteWeightedGraph`, `treeGraph`, inverse finite encodings, `treeGraph_connected` |
| Every closed neighborhood meets the `4*m` noncenters in exactly two vertices | `totalPrimeSum_closedNb` |
| If `1 <= w` and `3*w < 4*m`, no completion is possible in `2*w` rounds | `not_burnable_two_w`, `burning_lower_bound` |
| Covering sequences describe legal ignition calendars with delayed transmission, for the entire constructed family and every positive weight assignment | `burnable_iff_legal_activation` |
| A maximum weight is actually attained, and a least positive completion bound actually exists | `FiniteWeightedGraph.max_attained`, `burningNumber_cover`, `burningNumber_pos`, `burningNumber_le_iff` |
| Integer ceiling square root has its exact square characterization | `ceilSqrt_le_iff`, `ceilSqrt_square` |
| The 20-vertex graph of maximum weight 5 has burning number exactly 11; the proposed bound is 10 | `t4_counterexample_data`, `t4_burningNumber_eq_eleven` |
| Its legal process can finish by round `B` exactly when `11 <= B` | `t4_legal_iff_eleven_le` |
| The universal bound, in the finite weighted graph covering formulation, is false | `conjecture3_3_false` |
| Every member of the displayed infinite subfamily violates the ceiling bound | `infinite_family_ceiling_violation` |
| The additive violation is unbounded, with a graph witness for any requested gap | `unbounded_ceiling_gap`, `exists_arbitrarily_large_gap` |

All names in the last seven rows, except `burnable_iff_legal_activation`, are
in `VertexWeightedBurning.Formal`. Core and dynamic names are in
`VertexWeightedBurning`.

## Exact modeling choices

Vertices are explicitly in bijection with `Fin order`. Adjacency is symmetric
and irreflexive. Weights are positive, bounded above by the declared maximum,
and attain it. Connectivity means a walk exists between every pair of vertices.
No graph-order, maximum-weight, or connectivity certificate is assumed without
an explicit witness for the counterexample.

Walk weight includes the starting vertex and excludes the destination. Positive
weights let a walk be shortened to a path without increasing its weight. The
zero-based source `i` ignites in round `i+1`, leaving `B-1-i` rounds to propagate.
These conventions agree with Definitions 2.1-2.4 and Lemma 2.5 of the source.

`ActiveBy` models activation by a round using ignition, persistence, and
transmission after the transmitter's delay. `LegalCalendar` permits at most one
proposed source per round and requires that a chosen source was inactive at the
start of its round. The proof constructs a legal calendar by removing redundant
ignitions and proves that activation times are preserved. Concurrent transmission
and source selection are allowed. Transmission from a later persistent fact
only asserts a later valid deadline; it does not reset or accelerate fire.

The universal conjecture is expressed using the source's weighted-ball covering
characterization. The new dynamic equivalence is formalized on the entire
counterexample family, which suffices to identify the displayed graph's physical
completion time and to disprove the original universal claim. No separate
remaining-resistance counter state machine is implemented.

## Manuscript claims checked mathematically, not asserted as Lean theorems

The manuscript's edge count, acyclicity, maximum degree bound, extension to an
arbitrary connected graph on the centers, and real asymptotic corollaries are
not theorem statements in this dependency-free Lean project. Their mathematical
arguments were independently reviewed and are recorded in the audit reports.
In particular, the real limit calculation gives the stated lower limiting
ratio `4/sqrt(15)` and the weight/order limit `4/15`; no formal `liminf` or
little-o theorem is claimed.

The manuscript calls the displayed example minimal within its family without
providing its small-case argument. Independent finite cover certificates for
the smaller cases are included in `small-family-certificates.json`; they are
supplementary computations, not part of the Lean proof. No claim of minimality
among all graphs is made. The verified disproof does not depend on minimality,
the analytic limit, or any of those finite checks.

## Original source versus corrected source

The original Markdown attachment contains Lean source but does not compile
under the pinned Lean 4.36.0 toolchain. The original files and actual failed
compilation output are preserved in this directory. Compilation errors cause
its diagnostic axiom reports to contain `sorryAx`; those diagnostics are not
successful verification. The corrected project repairs the errors and adds
the semantic and numerical conclusions listed above. Only a successful final
`verification/receipt.json` certifies the corrected package.

The original manuscript is included unchanged. The archived original errors and
pre-repair audit are historical records and do not describe the repaired files.
The checker receipt establishes the formal statements and their axiom use; it
does not establish worldwide priority or external human peer review.
