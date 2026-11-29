import TreeForcing.GraphCanonicalEncoding
import TreeForcing.GraphTheorem

namespace TreeForcing

/-- Full graph theorem: all p>=5 and all n>=2p+1, on actual finite simple trees.
No graph-to-model hypothesis remains in this theorem. -/
theorem verified_graph_conjecture : GraphConjectureWithExplicitThreshold := by
  apply graph_conjecture_of_encodings
  intro n T _ hT hleaves
  obtain ⟨base, hbase⟩ := exists_branch_of_three_le_leaves hT hleaves
  exact exists_armEncoding_of_branch (G := T) hT hbase

/-- The original eventual nonexistence assertion follows with N(p)=2*p+1. -/
theorem verified_eventual_graph_conjecture : EventualGraphConjecture :=
  eventual_of_explicit_threshold verified_graph_conjecture

/-- An expanded closed statement of the no-greatest-tree conclusion. -/
theorem verified_tree_no_greatest (p n : ℕ) (hp : 5 ≤ p) (hn : 2 * p + 1 ≤ n) :
    ¬ ∃ T : SimpleGraph (Fin n), T.IsTree ∧ graphLeafCount T = p ∧
      ∀ U : SimpleGraph (Fin n), U.IsTree → graphLeafCount U = p →
        ∀ k : ℕ, graphCoefficient U k ≤ graphCoefficient T k := by
  intro hex
  obtain ⟨T, hT, hleaves, hgreatest⟩ := hex
  obtain ⟨U, hU, hUleaves, k, hlt⟩ := verified_graph_conjecture p n hp hn T hT hleaves
  exact (Nat.not_lt_of_ge (hgreatest U hU hUleaves k)) hlt

end TreeForcing
