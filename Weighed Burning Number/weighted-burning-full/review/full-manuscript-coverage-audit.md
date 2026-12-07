# Full manuscript coverage audit

Read-only review of the extracted three-page manuscript against the Lean sources, 2026-12-06. No source edits or repeated Lean builds were used for this audit. Generalization was inspected in its current completed source form; its build belongs to the parent task.

## Claim coverage

| PDF assertion | Lean coverage | Assessment |
|---|---|---|
| Finite nonempty simple graph, positive integral vertex weights, attained maximum | `FormalConsequences.FiniteWeightedGraph` | Explicit inverse vertex enumerations; `order_pos`, symmetry, irreflexivity, positivity, maximum bound and attainment are structure fields. |
| Directed walk weight excludes destination; empty walk has weight zero | `FormalConsequences.GraphWalk.weight`; core `Walk.weight` | Correct orientation. |
| Weighted distance is the minimum of walk weights | `Distances.weightedDistance`, `exists_walk_weight_eq_distance`, `weightedDistance_le_walk`, `weightedDistance_le_iff` | Connectivity supplies a real walk witness; no empty minimization. |
| Equation (1), with least positive burning time | `CoversIn`, `burningNumber`, `burningNumber_pos`, `burningNumber_le_iff`; `Distances.coversIn_iff_weighted_balls` | Sources are indexed by `Fin B`: manuscript source `t=i+1` has radius `B-1-i`. Minimum exists because igniting every vertex gives `coversIn_order`. |
| Generic legal-process/covering equivalence | `GenericDynamics.Generic.covers_iff_legal_completion`, `burningNumber_le_iff_legal`, `completion_iff_distance_balls` | **Applies to every `FiniteWeightedGraph` and every `B`, not just the tree family.** Transmission delay is the weight of the transmitting vertex. `G.weight_pos` is used to make recursive dependencies earlier. Connectivity is required only to define finite minimum distances, not for the cover/process equivalence. |
| Equation (2), constant weights scale ordinary distance, floor radius | `GraphWalk.weight_uniform`, `weightedDistance_uniform`, `uniform_weighted_ball` | Correct multiplication direction; integer division is the natural floor. The ball theorem explicitly requires `0<w`. |
| Definition 3, path centers and local five-vertex paths | Core `Vertex`, `adjB`; `GraphStructure.Structure.T`, neighborhood formulas, `center_adj` | The weighted `treeGraph` and `Structure.T` use the identical core adjacency, so there is no different-graph substitution. |
| Order `5m`, edges `4m+(m-1)=5m-1`, connected tree | `vertex_card`, `edge_card_construction`, `edge_card`, `connected`, `isTree` | Positive `m` hypotheses are present for connectivity and tree facts. |
| Maximum degree at most 4, exactly 4 when `m≥3` | `maxDegree_le_four`, `maxDegree_eq_four` | Actual Mathlib degree and maximum degree; an explicit interior center witnesses degree 4. |
| Noncenters are the disjoint union of four per block and have cardinality `4m` | `noncenters_eq`, `noncenter_card`, `blockNoncenters_card`, `blockNoncenters_pairwise_disjoint`, `noncenters_biUnion` | Exact finite-set content. |
| Lemma 4, all five local cases | `closed_noncenters_eq`, `closed_noncenter_card`; core `blockPrimeSum_closedNb` | Exact closed-neighborhood intersections, not an assumed counting capacity. |
| Theorem 5 and its union-counting obstruction | Core `not_burnable_two_w`, `burning_lower_bound`; `Formal.treeGraph_burning_lower_bound` | Both the nonexistence statement and actual-minimum inequality are proved. The first/last `w` slots are split with correct zero-based timing. |
| Corollary 6: order 20, maximum weight 5, exact burning number 11, ceiling 10, refutation | `t4_counterexample_data`, `t4_burningNumber_eq_eleven`, `conjecture3_3_false`; generic `physical_conjecture_false`, `t4_legal_minimum` | Both upper and lower bounds, and generic legal-process meaning. |
| Corollary 6 “minimal in this family” | `Minimality.small_family_satisfies_conjecture`, `t4_weights_below_five_satisfy_conjecture`, `t4_minimal_within_uniform_family` | All positive uniform weights for `m<4`, and all positive weights below 5 at `m=4`; legitimately lexicographic family minimality, not global graph minimality. |
| Explicit 11-source cover | Core `s4`, `t4_burnable_eleven` | The sequence matches the PDF exactly under zero-based indexing; witnesses are actual walks. Literal radius table and exact 12-vertex ball enumeration were not yet exposed as separate theorems at audit time. |
| Corollary 7(1), `m=3t+1,w=4t+1,t≥1` | `infinite_family_disproof`, `infinite_family_ceiling_violation`; `Asymptotics.lowerEnvelope_le_normalizedBurning` | Core parameter `k` represents `t=k+1`; covers every natural `t≥1`. Ceiling orientation is correct. |
| Corollary 7(2), arbitrary additive gaps | `unbounded_additive_gap`, `unbounded_ceiling_gap`, `exists_arbitrarily_large_gap` | The additive statement uses `ceil + gap ≤ burning`, avoiding truncated subtraction ambiguity. |
| Corollary 7(3), genuine real liminf ≥ `8/√60=4/√15>1` | `tendsto_lowerEnvelope_exact`, `normalizedBurning_liminf_lower_bound`, `four_div_sqrt_fifteen_gt_one`, decimal bounds | Correct lower-liminf orientation. Real liminf has both necessary boundedness witnesses, including the explicit upper bound 5. Approximation is certified by `1.0327<c<1.0329`. |
| Remark 8, weight/order tends to `4/15`; weight is not `o(order)` | `tendsto_weight_order_ratio`, `maxWeight_not_isLittleO_order`, `tendsto_asymptoticGraph_order` | Actual limits and Mathlib little-o, not a prose-only consequence. |
| Remark 8, cannot omit small-weight hypothesis | `no_vanishing_relative_error`, `no_unrestricted_order_error` | Rules out even eventual universal bounds with any error tending to zero as order tends to infinity. |
| Remark 8, arbitrary connected center graph | `Generalization.centerExtension`, `closed_noncenter_card`, `connected`, `burning_lower_bound`, `remark8` | Center graph is arbitrary with only connectivity for the connectedness conclusion. Counting obstruction actually needs no center-connectivity assumption. |

## Literal supporting assertions identified for follow-up

The mathematical conclusions above are covered. A strict assertion-by-assertion reading also includes these small proof details, which the parent has now assigned to a new `ManuscriptDetails.lean` module:

1. Exact 12-vertex radius-2 ball at `c₂` in the twenty-vertex tree, including equality with the listed set and cardinality 12.
2. All eleven displayed floor radii for `B=11,w=5`.
3. The exact difference identities `(8t+2)^2-nw=(4t+1)(t-1)` for `t≥1`, and `(31s+80)^2-nw=s²+20s+45>0`. Core arithmetic proves the needed inequalities through expanded polynomials rather than publishing these exact identities.

The explicit sequence `s4` and the upper-cover proof are already present; the follow-up may expose their floor-radius form as a convenience.

Follow-up completed: `ManuscriptDetails.lean` now proves the exact distance-defined twelve-vertex ball and its cardinality, all eleven floor radii, equality of the displayed source list with `s4`, the actual shortest-distance floor-radius cover, both exact polynomial identities with their sign conclusions, and the narrow rounding interval `1.03275 < 4/√15 < 1.03285`. `lake build ManuscriptDetails` succeeded; its printed axiom audits contain only `propext`, `Classical.choice`, and `Quot.sound`. This resolves the literal supporting assertions listed above.

## Model and scope checks

- No false premise, unexplained nonempty set, missing positivity witness, reversed ceiling comparison, or reversed limit comparison was found.
- Generic legal calendars allow at most one ignition per round and skip proposed sources already active at the start of that round. This matches the PDF's cover-based characterization, whose sources may repeat. The sources do **not** claim a separately formalized mandatory-ignition-in-every-unfinished-round convention; the PDF itself does not state that stronger operational convention.
- The name “smallest” should remain explicitly scoped to the positive uniform `T_m` family. No global minimality among all weighted graphs is asserted or proved.
- Bibliographic attribution of the external paper's Theorem 3.6 is not itself a replay of that paper's theorem. The manuscript's new necessity conclusion is independently formalized by the explicit counterexample family. The external covering lemma is independently reconstructed in `GenericDynamics` rather than assumed.
- Source scans found no `sorry`, `admit`, custom `axiom`, or `native_decide` declarations in the reviewed files. Printed axiom audits contain the expected logical foundations; build/axiom verification of the entire final assembly remains with the parent task.
