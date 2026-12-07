# Minimality.lean proof notes

Public namespace: VertexWeightedBurning.Formal.

- small_family_satisfies_conjecture: every m,w>0 with m<4 satisfies b(T_m,w) <= ceilSqrt(5*m*w).
- t4_weights_below_five_satisfy_conjecture: m=4 and 0<w<5 satisfies the bound.
- t4_minimal_within_uniform_family: combines these lexicographically.
- uniform_counterexample_requires_four_blocks and t4_counterexample_requires_weight_five give the contrapositive forms.

Proof: for w>=5*m-1, burningNumber <= order <= ceilSqrt(order*w). The latter follows from comparing the square of any integer below the order with order*(order-1). For smaller weights there are 24 parameter pairs at m=1,2,3, plus four pairs at m=4. Each has a source sequence and a fully executable canonical Walk. Canonical walks take the direct five-vertex path within a block, and otherwise go to the source center, travel monotonically along the center chain, and leave via the destination arm. The finite certificate condition checks actual Walk.weight values for every vertex using ordinary Lean kernel decide. valid_covers transports that result through treeGraph_covers_iff; no distance oracle is assumed. Ceiling values are established from integer square lower/upper brackets, without evaluating opaque square roots.

Standalone lake env lean Minimality.lean succeeds. All three printed public theorem dependency lists are exactly [propext, Classical.choice, Quot.sound], with no custom axiom, sorryAx, or native_decide.
