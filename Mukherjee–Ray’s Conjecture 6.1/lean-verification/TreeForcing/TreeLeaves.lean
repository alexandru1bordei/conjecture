import TreeForcing.TreeStructure

namespace TreeForcing
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem graphLeafCount_eq_sum :
    graphLeafCount G = ∑ v : V, if G.degree v = 1 then 1 else 0 := by
  classical
  have hnat (v : V) : Nat.card {w : V // G.Adj v w} = G.degree v := by
    rw [Nat.card_eq_fintype_card]
    exact G.card_neighborSet_eq_degree v
  simp only [graphLeafCount, hnat, Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]
  simp

/-- Three or more leaves force a branch vertex in a finite tree. -/
theorem exists_branch_of_three_le_leaves (hG : G.IsTree)
    (hleaf : 3 ≤ graphLeafCount G) : ∃ v, 3 ≤ G.degree v := by
  classical
  by_cases hn : Nontrivial V
  · letI : Nontrivial V := hn
    by_contra hb
    push Not at hb
    have hdeg (v : V) : G.degree v = 1 ∨ G.degree v = 2 := by
      have hpos := hG.connected.preconnected.degree_pos_of_nontrivial v
      have hlt := hb v
      omega
    have hsum : (∑ v : V, G.degree v) +
        (∑ v : V, if G.degree v = 1 then 1 else 0) = 2 * Fintype.card V := by
      rw [← Finset.sum_add_distrib]
      have hp (v : V) : G.degree v + (if G.degree v = 1 then 1 else 0) = 2 := by
        rcases hdeg v with h | h <;> simp [h]
      simp_rw [hp]
      simp [mul_comm]
    have hhand := G.sum_degrees_eq_twice_card_edges
    have heuler := hG.card_edgeFinset
    have hl := graphLeafCount_eq_sum (G := G)
    omega
  · letI : Subsingleton V := not_nontrivial_iff_subsingleton.mp hn
    have hz : graphLeafCount G = 0 := by
      rw [graphLeafCount_eq_sum]
      simp
    omega

/-- The span of branch vertices never contains a leaf. -/
theorem branchCore_degree_ne_one {x : V} (hx : x ∈ branchCore G) : G.degree x ≠ 1 := by
  classical
  intro hleaf
  obtain ⟨u, w, hu, hw, q, hq, hxq⟩ := hx
  have hxu : x ≠ u := by intro heq; subst u; omega
  have hxw : x ≠ w := by intro heq; subst w; omega
  have hsub : (G.neighborSet x).Subsingleton := by
    rw [← Set.ncard_le_one_iff_subsingleton, G.ncard_neighborSet]
    omega
  exact (hq.isTrail.notMem_support_of_subsingleton_neighborSet hxu hxw hsub) hxq

end TreeForcing
