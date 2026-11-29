import TreeForcing.Main

-- Independent expanded target: no extra assumptions or certificate arguments.
example (p n : ℕ) (hp : 5 ≤ p) (hn : 2 * p + 1 ≤ n) :
    ¬ ∃ T : SimpleGraph (Fin n), T.IsTree ∧ TreeForcing.graphLeafCount T = p ∧
      ∀ U : SimpleGraph (Fin n), U.IsTree → TreeForcing.graphLeafCount U = p →
        ∀ k : ℕ, TreeForcing.graphCoefficient U k ≤ TreeForcing.graphCoefficient T k :=
  TreeForcing.verified_tree_no_greatest p n hp hn

example (p n : ℕ) (hp : 5 ≤ p) (hn : 2 * p + 1 ≤ n)
    (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hleaves : TreeForcing.graphLeafCount T = p) :
    ∃ U : SimpleGraph (Fin n), U.IsTree ∧ TreeForcing.graphLeafCount U = p ∧
      ∃ k : ℕ, TreeForcing.graphCoefficient T k < TreeForcing.graphCoefficient U k :=
  TreeForcing.verified_graph_conjecture p n hp hn T hT hleaves

#print axioms TreeForcing.verified_graph_conjecture
#print axioms TreeForcing.verified_eventual_graph_conjecture
#print axioms TreeForcing.verified_tree_no_greatest
#print axioms TreeForcing.exists_armEncoding_of_branch
#print TreeForcing.GraphConjectureWithExplicitThreshold
#print TreeForcing.EventualGraphConjecture
