import TreeForcing.GraphSemantics

namespace TreeForcing

/-- The actual graph theorem, with the original graph-theoretic semantics.
This definition is a statement, not a proof of that statement. -/
def GraphConjectureWithExplicitThreshold : Prop :=
  ∀ p n : ℕ, 5 ≤ p → 2 * p + 1 ≤ n →
    ∀ T : SimpleGraph (Fin n), T.IsTree → graphLeafCount T = p →
      ∃ U : SimpleGraph (Fin n), U.IsTree ∧ graphLeafCount U = p ∧
        ∃ k : ℕ, graphCoefficient T k < graphCoefficient U k

/-- The eventual assertion of the source conjecture, stated on actual graphs. -/
def EventualGraphConjecture : Prop :=
  ∀ p : ℕ, 5 ≤ p → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ¬ ∃ T : SimpleGraph (Fin n), T.IsTree ∧ graphLeafCount T = p ∧
      ∀ U : SimpleGraph (Fin n), U.IsTree → graphLeafCount U = p →
        ∀ k : ℕ, graphCoefficient U k ≤ graphCoefficient T k

/-- Checking this implication does not assert its hypothesis. -/
theorem eventual_of_explicit_threshold (h : GraphConjectureWithExplicitThreshold) :
    EventualGraphConjecture := by
  intro p hp
  refine ⟨2 * p + 1, ?_⟩
  intro n hn hex
  obtain ⟨T, hT, hleaves, hgreatest⟩ := hex
  obtain ⟨U, hU, hUleaves, k, hlt⟩ := h p n hp hn T hT hleaves
  exact (Nat.not_lt_of_ge (hgreatest U hU hUleaves k)) hlt

end TreeForcing
