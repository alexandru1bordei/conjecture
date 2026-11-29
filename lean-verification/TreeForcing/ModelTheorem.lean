import TreeForcing.ArmCounts
import TreeForcing.BalancedConstruction
import TreeForcing.LowCounts

namespace TreeForcing.ArmModel

/-- The full extremal assertion for finite core-and-arm models.
The graph theorem additionally requires the graph-to-model equivalence. -/
theorem no_greatest_arm_model (p n : ℕ) (hp : 5 ≤ p) (hn : 2 * p + 1 ≤ n) :
    ∀ M : ArmModel p, M.order = n →
      ∃ U : ArmModel p, U.order = n ∧ ∃ k, M.coefficient k < U.coefficient k := by
  intro M hM
  by_cases hc : M.coreSize = 1
  · obtain ⟨D, hD, hlt⟩ := star_low_coefficient_strictly_beaten (n := n) hp (by omega) M hc
    exact ⟨D, hD, p, hlt⟩
  · obtain ⟨B, hB, hBc, t, ht, hBt⟩ := exists_balanced p n hp hn
    have hMc : 2 ≤ M.coreSize := by have := M.core_pos; omega
    have hMB : M.order = B.order := hM.trans hB.symm
    obtain ⟨d, hd, hlt⟩ := nonStar_separation M B ht hBc hBt hMc hMB
    refine ⟨B, hB, n - d, ?_⟩
    have hdM : d ≤ M.order := by omega
    rw [← hM, coefficient_eq_omissionCount M d hdM]
    rw [hMB, coefficient_eq_omissionCount B d hd]
    exact hlt

#print axioms no_greatest_arm_model

end TreeForcing.ArmModel
