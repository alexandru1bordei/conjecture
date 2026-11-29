import TreeForcing.GraphDecomposition
import TreeForcing.GraphPathClassification
import TreeForcing.GraphEncoding
import Mathlib.Data.Fintype.EquivFin

namespace TreeForcing

open SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

structure TreeArmCoordinates where
  attachment : ∀ c : (outsideCoreGraph G).ConnectedComponent, CoreAttachment c
  pathIso : ∀ c : (outsideCoreGraph G).ConnectedComponent,
    c.toSimpleGraph ≃g pathGraph (Fintype.card c)
  root_zero : ∀ c, (pathIso c (attachment c).root).val = 0

noncomputable def treeArmCoordinates (hG : G.IsTree)
    {base : V} (hbase : 3 ≤ G.degree base) : TreeArmCoordinates G := by
  classical
  let A := componentAttachment hG.connected hbase
  have hex : ∀ c : (outsideCoreGraph G).ConnectedComponent,
      ∃ e : c.toSimpleGraph ≃g pathGraph (Fintype.card c), (e (A c).root).val = 0 := by
    intro c
    exact rooted_pathGraphIso_card c.toSimpleGraph (component_isTree hG.isAcyclic c)
      (component_degree_le_two c) (A c).root (component_root_degree_le_one c (A c))
  exact
    { attachment := A
      pathIso := fun c => Classical.choose (hex c)
      root_zero := fun c => Classical.choose_spec (hex c) }

namespace TreeArmCoordinates

variable {G} (C : TreeArmCoordinates G)

noncomputable def coreEquiv : branchCore G ≃ Fin (Fintype.card (branchCore G)) :=
  Fintype.equivFin _

noncomputable def componentEquiv : (outsideCoreGraph G).ConnectedComponent ≃
    Fin (Fintype.card (outsideCoreGraph G).ConnectedComponent) := Fintype.equivFin _

noncomputable def model (hc : 0 < Fintype.card (branchCore G)) :
    ArmModel (Fintype.card (outsideCoreGraph G).ConnectedComponent) where
  coreSize := Fintype.card (branchCore G)
  core_pos := hc
  attach := fun i => coreEquiv (C.attachment ((componentEquiv (G := G)).symm i)).core
  length := fun i => Fintype.card ((componentEquiv (G := G)).symm i)
  length_pos := by
    intro i
    let c := (componentEquiv (G := G)).symm i
    exact Fintype.card_pos_iff.mpr c.nonempty_supp.to_subtype

noncomputable def coreGraph : SimpleGraph (Fin (Fintype.card (branchCore G))) :=
  (G.induce (branchCore G)).map (coreEquiv (G := G))

noncomputable def coreGraphIso : G.induce (branchCore G) ≃g coreGraph (G := G) :=
  SimpleGraph.Iso.map (coreEquiv (G := G)) (G.induce (branchCore G))

noncomputable def armVertexEquiv (hc : 0 < Fintype.card (branchCore G)) :
    (Σ i : Fin (Fintype.card (outsideCoreGraph G).ConnectedComponent),
      Fin ((C.model hc).length i)) ≃
      (Σ c : (outsideCoreGraph G).ConnectedComponent, c) :=
  Equiv.sigmaCongr (componentEquiv (G := G)).symm
    (fun i => (C.pathIso ((componentEquiv (G := G)).symm i)).toEquiv.symm)

noncomputable def vertexEquiv (hc : 0 < Fintype.card (branchCore G)) :
    (C.model hc).Vertex ≃ V := by
  classical
  exact (Equiv.sumCongr (coreEquiv (G := G)).symm
    ((C.armVertexEquiv hc).trans
      (outsideCoreGraph G).verticesEquivSigmaConnectedComponent.symm)).trans
    (Equiv.sumCompl (fun v : V => v ∈ branchCore G))

@[simp] theorem vertexEquiv_inl (hc : 0 < Fintype.card (branchCore G))
    (u : Fin (Fintype.card (branchCore G))) :
    C.vertexEquiv hc (.inl u) = ((coreEquiv (G := G)).symm u).val := rfl

@[simp] theorem vertexEquiv_inr (hc : 0 < Fintype.card (branchCore G))
    (i : Fin (Fintype.card (outsideCoreGraph G).ConnectedComponent))
    (k : Fin ((C.model hc).length i)) :
    C.vertexEquiv hc (.inr ⟨i, k⟩) =
      (((C.pathIso ((componentEquiv (G := G)).symm i)).symm k).val).val := rfl


end TreeArmCoordinates
end TreeForcing
