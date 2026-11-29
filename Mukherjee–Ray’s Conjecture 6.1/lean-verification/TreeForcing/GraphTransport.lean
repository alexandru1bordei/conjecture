import TreeForcing.GraphSemantics
import Mathlib.Data.Fintype.EquivFin

namespace TreeForcing

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem ConnectedForcing.transport_iso (e : G ≃g H) {S : Set V}
    (hS : ConnectedForcing G S) : ConnectedForcing H (e '' S) := by
  have hbij : Set.BijOn e S (e '' S) :=
    ⟨fun v hv => ⟨v, hv, rfl⟩,
      fun _ _ _ _ h => e.injective h,
      fun _ h => h⟩
  refine ⟨(e.induce hbij).connected_iff.mp hS.1, ?_⟩
  intro w
  obtain ⟨v, rfl⟩ := e.surjective w
  exact (hS.2 v).transport e.toEquiv (fun u v => e.map_adj_iff.symm)

theorem ConnectedForcing.iso_iff (e : G ≃g H) (S : Set V) :
    ConnectedForcing G S ↔ ConnectedForcing H (e '' S) := by
  constructor
  · exact ConnectedForcing.transport_iso e
  · intro hS
    have hback := hS.transport_iso e.symm
    change ConnectedForcing G (e.toEquiv.symm '' (e.toEquiv '' S)) at hback
    rw [e.toEquiv.symm_image_image] at hback
    exact hback

theorem graphCoefficient_iso [Fintype V] [Fintype W]
    (e : G ≃g H) (k : ℕ) : graphCoefficient G k = graphCoefficient H k := by
  classical
  unfold graphCoefficient
  apply Fintype.card_congr
  refine (Equiv.finsetCongr e.toEquiv).subtypeEquiv ?_
  intro S
  change (S.card = k ∧ ConnectedForcing G (S : Set V)) ↔
    ((S.map e.toEquiv.toEmbedding).card = k ∧
      ConnectedForcing H ((S.map e.toEquiv.toEmbedding) : Set W))
  rw [Finset.card_map, Finset.coe_map]
  exact and_congr Iff.rfl (ConnectedForcing.iso_iff e (S : Set V))

theorem graphLeafCount_iso (e : G ≃g H) : graphLeafCount G = graphLeafCount H := by
  unfold graphLeafCount
  apply Nat.card_congr
  refine e.toEquiv.subtypeEquiv ?_
  intro v
  have hcard : Nat.card {w : V // G.Adj v w} =
      Nat.card {w : W // H.Adj (e v) w} := Nat.card_congr (e.mapNeighborSet v)
  rw [hcard]
  rfl

/-- Relabel a finite graph by the standard finite type, retaining every edge. -/
noncomputable def reindexGraph [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (hcard : Fintype.card V = n) : SimpleGraph (Fin n) :=
  G.map (Fintype.equivFinOfCardEq hcard)

noncomputable def reindexGraphIso [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (hcard : Fintype.card V = n) : G ≃g reindexGraph G hcard :=
  SimpleGraph.Iso.map (Fintype.equivFinOfCardEq hcard) G

theorem reindexGraph_isTree_iff [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (hcard : Fintype.card V = n) : (reindexGraph G hcard).IsTree ↔ G.IsTree :=
  (reindexGraphIso G hcard).isTree_iff.symm

theorem reindexGraph_coefficient [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (hcard : Fintype.card V = n) (k : ℕ) :
    graphCoefficient (reindexGraph G hcard) k = graphCoefficient G k :=
  (graphCoefficient_iso (reindexGraphIso G hcard) k).symm

theorem reindexGraph_leafCount [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (hcard : Fintype.card V = n) :
    graphLeafCount (reindexGraph G hcard) = graphLeafCount G :=
  (graphLeafCount_iso (reindexGraphIso G hcard)).symm

end TreeForcing
