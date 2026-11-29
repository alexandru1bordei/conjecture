import TreeForcing.ArmTree
import TreeForcing.TreeStructure
import TreeForcing.GraphCounts
import TreeForcing.GraphCardinality
import TreeForcing.GraphTransport

namespace TreeForcing.ArmModel
open SimpleGraph
variable {p : ℕ} (M : ArmModel p)

/-- Data sufficient to realize an arm model as an actual tree whose core is forced. -/
structure GraphRealization where
  coreGraph : SimpleGraph (Fin M.coreSize)
  core_connected : coreGraph.Connected
  tree : (M.armGraph coreGraph).IsTree
  core_branch : ∀ u : Fin M.coreSize,
    3 ≤ Nat.card {w : M.Vertex // (M.armGraph coreGraph).Adj (.inl u) w}

namespace GraphRealization
variable {M} (R : M.GraphRealization)

theorem core_mem {S : Set M.Vertex}
    (hS : ConnectedForcing (M.armGraph R.coreGraph) S) (u : Fin M.coreSize) :
    Sum.inl u ∈ S := by
  classical
  apply branch_mem_of_connectedForcing R.tree.isAcyclic hS
  have h := R.core_branch u
  rw [Nat.card_eq_fintype_card] at h
  change 3 ≤ Fintype.card ((M.armGraph R.coreGraph).neighborSet (.inl u)) at h
  exact h.trans_eq ((M.armGraph R.coreGraph).card_neighborSet_eq_degree
    (Sum.inl u : M.Vertex))

theorem coefficient_eq (k : ℕ) :
    graphCoefficient (M.armGraph R.coreGraph) k = M.coefficient k :=
  M.graphCoefficient_eq_coefficient R.coreGraph R.core_connected
    (fun _ hS u => R.core_mem hS u) k

theorem leaves_eq : graphLeafCount (M.armGraph R.coreGraph) = p :=
  M.graphLeafCount_eq R.coreGraph (fun u => by have := R.core_branch u; omega)

include R in
theorem exists_graph {n : ℕ} (hn : M.order = n) :
    ∃ U : SimpleGraph (Fin n), U.IsTree ∧ graphLeafCount U = p ∧
      ∀ k, graphCoefficient U k = M.coefficient k := by
  classical
  have hcard : Fintype.card M.Vertex = n := by
    simpa only [Nat.card_eq_fintype_card] using (M.vertex_card.trans hn)
  refine ⟨reindexGraph (M.armGraph R.coreGraph) hcard, ?_, ?_, ?_⟩
  · exact (reindexGraph_isTree_iff _ _).mpr R.tree
  · rw [reindexGraph_leafCount]
    exact R.leaves_eq
  · intro k
    rw [reindexGraph_coefficient]
    exact R.coefficient_eq k

end GraphRealization

theorem small_complete_core_isTree (hsmall : M.coreSize ≤ 2) :
    (⊤ : SimpleGraph (Fin M.coreSize)).IsTree := by
  haveI : Nonempty (Fin M.coreSize) := ⟨⟨0, M.core_pos⟩⟩
  refine ⟨SimpleGraph.connected_top, ?_⟩
  apply SimpleGraph.IsAcyclic.of_card_le_two
  simpa using hsmall

noncomputable def completeRealization (hsmall : M.coreSize ≤ 2)
    (hbranch : ∀ u : Fin M.coreSize,
      3 ≤ Nat.card {w : M.Vertex // (M.armGraph ⊤).Adj (.inl u) w}) :
    M.GraphRealization where
  coreGraph := ⊤
  core_connected := by
    haveI : Nonempty (Fin M.coreSize) := ⟨⟨0, M.core_pos⟩⟩
    exact SimpleGraph.connected_top
  tree := M.armGraph_isTree _ (M.small_complete_core_isTree hsmall)
  core_branch := hbranch

end TreeForcing.ArmModel
