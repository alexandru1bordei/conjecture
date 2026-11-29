import TreeForcing.TreeStructure
import TreeForcing.TreeLeaves
import TreeForcing.GraphCounts
import TreeForcing.GraphTransport
import TreeForcing.GraphCardinality

namespace TreeForcing
open SimpleGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)

/-- A concrete arm-coordinate description of a graph, with its core in the branch span.
Existence of this data for every relevant tree is a separate structural theorem. -/
structure ForcingArmEncoding where
  model : ArmModel p
  coreGraph : SimpleGraph (Fin model.coreSize)
  core_connected : coreGraph.Connected
  iso : G ≃g model.armGraph coreGraph
  core_origin : ∀ u : Fin model.coreSize, iso.symm (.inl u) ∈ branchCore G

namespace ForcingArmEncoding
variable {G p} (E : ForcingArmEncoding G p)

theorem order_eq_card : E.model.order = Nat.card V :=
  E.model.vertex_card.symm.trans (Nat.card_congr E.iso.toEquiv.symm)

theorem core_mem (hG : G.IsAcyclic) {S : Set E.model.Vertex}
    (hS : ConnectedForcing (E.model.armGraph E.coreGraph) S)
    (u : Fin E.model.coreSize) : Sum.inl u ∈ S := by
  have hback := hS.transport_iso E.iso.symm
  have hm := branchCore_subset_connectedForcing hG hback (E.core_origin u)
  obtain ⟨w, hw, heq⟩ := hm
  have heqw : w = Sum.inl u := E.iso.symm.injective heq
  exact heqw ▸ hw

theorem coefficient_eq (hG : G.IsAcyclic) (k : ℕ) :
    graphCoefficient G k = E.model.coefficient k := by
  rw [graphCoefficient_iso E.iso]
  exact E.model.graphCoefficient_eq_coefficient E.coreGraph E.core_connected
    (fun _ hS u => E.core_mem hG hS u) k

include E in
set_option backward.isDefEq.respectTransparency false in
theorem leaves_eq : graphLeafCount G = p := by
  classical
  rw [graphLeafCount_iso E.iso]
  apply E.model.graphLeafCount_eq E.coreGraph
  intro u hleaf
  have hcard := Nat.card_congr (E.iso.symm.mapNeighborSet (Sum.inl u))
  have hleafG : Nat.card {w : V // G.Adj (E.iso.symm (.inl u)) w} = 1 :=
    hcard.symm.trans hleaf
  have hdeg : G.degree (E.iso.symm (.inl u)) = 1 := by
    rw [Nat.card_eq_fintype_card] at hleafG
    change Fintype.card (G.neighborSet (E.iso.symm (Sum.inl u : E.model.Vertex))) = 1 at hleafG
    exact (G.card_neighborSet_eq_degree (E.iso.symm (Sum.inl u : E.model.Vertex))).symm.trans hleafG
  exact branchCore_degree_ne_one (E.core_origin u) hdeg

end ForcingArmEncoding

theorem matching_encoding_of_exists {p : ℕ} (hleaf : graphLeafCount G = p)
    (hex : ∃ q, Nonempty (ForcingArmEncoding G q)) :
    Nonempty (ForcingArmEncoding G p) := by
  obtain ⟨q, ⟨E⟩⟩ := hex
  have hqp : q = p := E.leaves_eq.symm.trans hleaf
  exact hqp ▸ (Nonempty.intro E)

end TreeForcing
