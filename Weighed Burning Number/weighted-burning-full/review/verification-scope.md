# Full-manuscript formalization scope

This ledger concerns the mathematical statements **proved or newly asserted by the supplied three-page manuscript**, preserved unchanged as [original-manuscript.pdf](original-manuscript.pdf). Its target is Conjecture 3.3 of [arXiv:2612.02839v1](https://arxiv.org/html/2612.02839v1).

The previous counterexample-only package left structural and analytic claims outside Lean. Those omissions have now been supplied by the following modules. Earlier audit documents are preserved as historical records; this ledger and the current formal sources supersede their former lists of missing claims.

## Main statements and definitions

| PDF item | Exact formal evidence |
| --- | --- |
| Finite simple graph, exact order, positive weights and attained maximum | `Formal.FiniteWeightedGraph`, explicit inverse finite encodings, positivity/maximality fields and constructed instances |
| Definition 1: directed weighted walk distance as an actual minimum | `Formal.weightedDistance`, `exists_walk_weight_eq_distance`, `weightedDistance_le_walk`, `weightedDistance_le_iff` |
| Equation (1): distance-ball cover and legal completion | `Formal.Generic.completion_iff_distance_balls`, `burningNumber_le_iff_legal`, for **all finite positive-weighted graphs** |
| Equation (2): uniform delay multiplies ordinary graph distance; ball radius is the integer floor | `weightedDistance_uniform`, `uniform_weighted_ball`, using mathlib's actual `SimpleGraph.dist` |
| Real square root and ceiling in Conjecture 2 | `ceilSqrt_eq_real_ceiling`; `Manuscript.real_ceiling_conjecture_false` uses the real square root and its ceiling literally |
| Definition 3: the weighted graph and structural graph are the same construction | `Manuscript.model_graph_eq` |
| Order 5m, disjoint four-vertex noncenter blocks, noncenter count 4m | `Structure.vertex_card`, `noncenter_card`, `blockNoncenters_pairwise_disjoint`, `noncenters_biUnion` |
| Edges 4m+(m−1)=5m−1, connectedness and tree property | `Structure.edge_card_construction`, `edge_card`, `connected`, `isTree` |
| Exact local degrees, degree bound 4 and sharpness for m≥3 | `Structure.degree_center`, local `degree_*` lemmas, `degree_le_four`, `maxDegree_eq_four` |
| Lemma 4: each actual closed neighborhood contains exactly two noncenters | `Structure.closed_noncenters_eq`, `closed_noncenter_card` |
| Theorem 5: if 3w<4m, burning number ≥2w+1 | Core counting proof and `Formal.treeGraph_burning_lower_bound` |
| Corollary 6: exact 20-vertex, weight-5 burning number 11 and real ceiling bound 10 | `t4_counterexample_data`, `Manuscript.t4_real_counterexample`, `Generic.t4_legal_minimum` |
| Corollary 6: minimal within this uniform family | `t4_minimal_within_uniform_family`: all positive weights for m<4, and all positive w<5 for m=4 |
| Explicit 12-vertex radius-2 ball, source sequence, all eleven radii and actual distance-ball cover | `ManuscriptDetails.t4_radius_two_ball_eq`, `t4_radius_two_ball_card`, `t4_displayed_sources_eq_s4`, `t4_all_floor_radii`, `t4_displayed_floor_cover` |
| Corollary 7(1): infinite ceiling violations | `infinite_family_ceiling_violation` and the exact polynomial difference/sign lemmas in `ManuscriptDetails` |
| Corollary 7(2): unbounded additive gap ≥s+3 | `unbounded_ceiling_gap`, `exists_arbitrarily_large_gap`, exact positive polynomial difference |
| Corollary 7(3): genuine real liminf ≥8/√60=4/√15>1 | `tendsto_lowerEnvelope_exact`, `eight_div_sqrt_sixty_eq_four_div_sqrt_fifteen`, `normalizedBurning_liminf_lower_bound`, `four_div_sqrt_fifteen_gt_one` |
| Decimal approximation 1.0328 | `ManuscriptDetails.four_decimal_rounding` proves 1.03275<constant<1.03285 |
| Remark 8: weight/order tends to 4/15 and weight is not little-o of order | `tendsto_weight_order_ratio`, `maxWeight_not_isLittleO_order` |
| Remark 8: the small-weight hypothesis cannot simply be omitted | `no_vanishing_relative_error`, `no_unrestricted_order_error` rule out even eventual universal relative bounds with an error tending to zero |
| Remark 8: arbitrary connected center graph, star and clique examples | `Generalization.remark8`, `remark8_exists`, `star_center_example`, `clique_center_example` |

`Manuscript.full_manuscript` constructs a closed `Certificate` collecting the main results and their generic definitions. `Audit.lean` exposes the expanded types; `IndependentAudit.lean` applies the public results independently, including the literal real-ceiling legal-process refutation. The full verifier additionally checks every owned declaration, including proof-detail lemmas not selected as headline targets.

## Semantic choices

Vertices are explicitly in bijection with `Fin order`, so order is certified rather than a label. The declared maximum is an upper bound at every vertex and is attained. Adjacency is symmetric and irreflexive. The constructed examples carry all these certificates and explicit connectivity proofs.

Walk weight includes the transmitter at the beginning of each edge and excludes the final destination, matching the manuscript. On connected graphs the weighted minimum exists. The ordinary metric in the scaling theorem is mathlib's shortest-walk distance; its unreachable junk value is never used because connectivity is supplied.

A source indexed by `i : Fin B` ignites in round `i+1`, leaving exactly `B-1-i` rounds. Generic activation permits ignition, persistence, and transmission after the transmitter's positive delay. Legality checks that a selected source was inactive at the start of its round. Already-active proposals are skipped by a proved construction that preserves activation times. Thus the manuscript's repeated cover centers are legitimate. A persistent activation fact transmitted at a later time only gives a later valid deadline and cannot accelerate fire. No separate resistance-counter machine is needed for these activation-by-round statements.

All limits are real-valued limits along natural indices tending to infinity. The real liminf proof supplies the boundedness hypotheses explicitly; it is not an unbounded or empty-set default. The family order tends to infinity. Minimality is scoped exactly to the positive uniform T_m family; no global graph-minimality claim is introduced.

The finite computations in `Minimality.lean` and `ManuscriptDetails.lean` use ordinary kernel-checked `decide` proofs on actual walks or finite adjacency. They are not native proof oracles and are not numerical searches used in place of the universal disproof. Infinite/unbounded/asymptotic statements remain universally quantified theorems.

## What “full manuscript” does not mean

Bibliographic dates, authorship and historical priority are not Lean propositions. The external article's entire previously proved Theorem 3.6 is not rederived: the manuscript's own new conclusion that its hypothesis cannot simply be deleted is independently proved from the explicit family. The external covering lemma needed by the manuscript is reconstructed here for all finite positive-weighted graphs. No manuscript result or unproved analytic premise is introduced as an axiom.

The original attachments and their initial compilation errors are preserved for transparency. They are historical inputs, not the current corrected proof. The actual final mechanical status is recorded only by `verification/receipt.json` and its matching source hashes and compressed logs. Formal verification does not establish worldwide priority or external human peer review.
