import TreeForcing.GraphCanonicalData

namespace TreeForcing
open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
namespace TreeArmCoordinates
variable (C : TreeArmCoordinates G)

theorem mixed_adj_iff (hG : G.IsTree) {base : V} (hbase : 3 ≤ G.degree base)
    (hc : 0 < Fintype.card (branchCore G))
    (u : Fin (Fintype.card (branchCore G)))
    (i : Fin (Fintype.card (outsideCoreGraph G).ConnectedComponent))
    (k : Fin ((C.model hc).length i)) :
    G.Adj (C.vertexEquiv hc (.inl u)) (C.vertexEquiv hc (.inr ⟨i, k⟩)) ↔
      u = (C.model hc).attach i ∧ k.val = 0 := by
  classical
  rw [vertexEquiv_inl, vertexEquiv_inr]
  simpa only [model, Equiv.symm_apply_eq] using
    (component_path_core_adj_iff hG hbase
      ((componentEquiv (G := G)).symm i)
      (C.attachment ((componentEquiv (G := G)).symm i))
      (C.pathIso ((componentEquiv (G := G)).symm i))
      (C.root_zero ((componentEquiv (G := G)).symm i))
      ((coreEquiv (G := G)).symm u) k)

theorem outside_adj_iff (hc : 0 < Fintype.card (branchCore G))
    (i j : Fin (Fintype.card (outsideCoreGraph G).ConnectedComponent))
    (k : Fin ((C.model hc).length i)) (l : Fin ((C.model hc).length j)) :
    G.Adj (C.vertexEquiv hc (.inr ⟨i, k⟩)) (C.vertexEquiv hc (.inr ⟨j, l⟩)) ↔
      i = j ∧ (k.val + 1 = l.val ∨ l.val + 1 = k.val) := by
  classical
  rw [vertexEquiv_inr, vertexEquiv_inr]
  constructor
  · intro hadj
    have hcomp := component_eq_of_adj ((componentEquiv (G := G)).symm i)
      ((componentEquiv (G := G)).symm j)
      ((C.pathIso _).symm k) ((C.pathIso _).symm l) hadj
    have hij : i = j := (componentEquiv (G := G)).symm.injective hcomp
    subst j
    refine ⟨rfl, ?_⟩
    exact (component_path_adj_iff _ (C.pathIso _) k l).mp hadj
  · rintro ⟨rfl, hadj⟩
    exact (component_path_adj_iff _ (C.pathIso _) k l).mpr hadj



end TreeArmCoordinates
end TreeForcing
