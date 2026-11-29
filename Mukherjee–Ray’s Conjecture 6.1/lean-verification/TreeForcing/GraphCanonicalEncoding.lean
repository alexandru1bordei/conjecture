import TreeForcing.GraphCanonicalAdjacency

namespace TreeForcing
open SimpleGraph
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
namespace TreeArmCoordinates
variable (C : TreeArmCoordinates G)

noncomputable def graphIso (hG : G.IsTree) {base : V} (hbase : 3 ≤ G.degree base)
    (hc : 0 < Fintype.card (branchCore G)) :
    (C.model hc).armGraph (coreGraph (G := G)) ≃g G where
  toEquiv := C.vertexEquiv hc
  map_rel_iff' := by
    intro u v
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        change G.Adj ((coreEquiv (G := G)).symm u).val
          ((coreEquiv (G := G)).symm v).val ↔ (coreGraph (G := G)).Adj u v
        exact (coreGraphIso (G := G)).symm.map_adj_iff
      | inr v =>
        rcases v with ⟨i, k⟩
        exact C.mixed_adj_iff hG hbase hc u i k
    | inr u =>
      rcases u with ⟨i, k⟩
      cases v with
      | inl v =>
        rw [G.adj_comm]
        exact C.mixed_adj_iff hG hbase hc v i k
      | inr v =>
        rcases v with ⟨j, l⟩
        exact C.outside_adj_iff hc i j k l

end TreeArmCoordinates

noncomputable def canonicalArmEncoding (hG : G.IsTree)
    {base : V} (hbase : 3 ≤ G.degree base) :
    ForcingArmEncoding G (Fintype.card (outsideCoreGraph G).ConnectedComponent) := by
  classical
  let C := treeArmCoordinates G hG hbase
  have hc : 0 < Fintype.card (branchCore G) :=
    Fintype.card_pos_iff.mpr ⟨⟨base, branch_mem_branchCore hbase⟩⟩
  exact
    { model := C.model hc
      coreGraph := TreeArmCoordinates.coreGraph (G := G)
      core_connected :=
        (TreeArmCoordinates.coreGraphIso (G := G)).connected_iff.mp
          (branchCore_connected hG.connected hbase)
      iso := (C.graphIso hG hbase hc).symm
      core_origin := fun u => ((TreeArmCoordinates.coreEquiv (G := G)).symm u).property }

theorem exists_armEncoding_of_branch (hG : G.IsTree)
    {base : V} (hbase : 3 ≤ G.degree base) :
    ∃ q : ℕ, Nonempty (ForcingArmEncoding G q) :=
  ⟨_, ⟨canonicalArmEncoding (G := G) hG hbase⟩⟩

end TreeForcing
