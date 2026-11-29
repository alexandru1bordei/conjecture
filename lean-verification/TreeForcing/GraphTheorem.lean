import TreeForcing.GraphEncoding
import TreeForcing.GraphWitnesses
import TreeForcing.ArmCounts
import TreeForcing.GraphTarget

namespace TreeForcing
open ArmModel

/-- The extremal argument on actual graph coefficients, given a concrete encoding of T. -/
theorem graph_improvement_of_encoding {p n : ℕ} (hp : 5 ≤ p) (hn : 2 * p + 1 ≤ n)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (E : ForcingArmEncoding T p) :
    ∃ U : SimpleGraph (Fin n), U.IsTree ∧ graphLeafCount U = p ∧
      ∃ k, graphCoefficient T k < graphCoefficient U k := by
  classical
  have hM : E.model.order = n := by simpa using E.order_eq_card
  by_cases hc : E.model.coreSize = 1
  · obtain ⟨D, _, hD, hDp, ⟨R⟩⟩ := exists_double_graph (n := n) hp (by omega)
    obtain ⟨U, hU, hleaf, hcoeff⟩ := R.exists_graph hD
    refine ⟨U, hU, hleaf, p, ?_⟩
    rw [E.coefficient_eq hT.isAcyclic p, hcoeff p]
    rw [coefficient_leaves_of_coreSize_one E.model (by omega) hc, hDp]
    omega
  · obtain ⟨B, hB, hBc, ⟨t, ht, hBt⟩, ⟨R⟩⟩ := exists_balanced_graph p n hp hn
    have hMc : 2 ≤ E.model.coreSize := by have := E.model.core_pos; omega
    have hMB : E.model.order = B.order := hM.trans hB.symm
    obtain ⟨d, hd, hlt⟩ := nonStar_separation E.model B ht hBc hBt hMc hMB
    obtain ⟨U, hU, hleaf, hcoeff⟩ := R.exists_graph hB
    refine ⟨U, hU, hleaf, n - d, ?_⟩
    rw [E.coefficient_eq hT.isAcyclic (n - d), hcoeff (n - d)]
    have hdM : d ≤ E.model.order := by omega
    calc
      E.model.coefficient (n - d) = E.model.omissionCount d := by
        simpa only [hM] using E.model.coefficient_eq_omissionCount d hdM
      _ < B.omissionCount d := hlt
      _ = B.coefficient (n - d) := by
        simpa only [hB] using (B.coefficient_eq_omissionCount d hd).symm

/-- The only extra premise here is the explicitly stated structural encoding theorem.
This is a reduction, not a closed proof of the graph conjecture. -/
theorem graph_conjecture_of_encodings
    (hencode : ∀ (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
      T.IsTree → 3 ≤ graphLeafCount T →
        ∃ q, Nonempty (ForcingArmEncoding T q)) :
    GraphConjectureWithExplicitThreshold := by
  classical
  intro p n hp hn T hT hleaf
  obtain ⟨E⟩ := matching_encoding_of_exists T hleaf (hencode n T hT (by omega))
  exact graph_improvement_of_encoding hp hn T hT E

end TreeForcing
