import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-!
Ordinary zero forcing on actual simple graphs.

`Black G S v` is the least closure of the initial set under the usual rule:
a colored source may color its sole uncolored neighbor.  Allowing the rule
to target a vertex already in the closure does not change that closure.
This inductive presentation is also used by the public trureturing
ZeroForcingThree formalization; the development here is self contained.
-/

namespace TreeForcing

variable {V W : Type*}

inductive Black (G : SimpleGraph V) (S : Set V) : V → Prop
  | initial {v : V} : v ∈ S → Black G S v
  | force {u v : V} : Black G S u → G.Adj u v →
      (∀ w : V, G.Adj u w → w ≠ v → Black G S w) → Black G S v

def IsZeroForcing (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v, Black G S v

def ConnectedForcing (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.induce S).Connected ∧ IsZeroForcing G S

noncomputable def graphCoefficient [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ := by
  classical
  exact Fintype.card {S : Finset V // S.card = k ∧ ConnectedForcing G (S : Set V)}

noncomputable def graphLeafCount (G : SimpleGraph V) : ℕ :=
  Nat.card {v : V // Nat.card {w : V // G.Adj v w} = 1}

theorem Black.mono {G : SimpleGraph V} {S T : Set V} {v : V}
    (hST : S ⊆ T) (h : Black G S v) : Black G T v := by
  induction h with
  | initial hv => exact .initial (hST hv)
  | force hu huv hall ihu ihall =>
      exact .force ihu huv fun w huw hwv => ihall w huw hwv

theorem Black.bind {G : SimpleGraph V} {S T : Set V} {v : V}
    (hST : ∀ u ∈ T, Black G S u) (h : Black G T v) : Black G S v := by
  induction h with
  | initial hv => exact hST _ hv
  | force hu huv hall ihu ihall =>
      exact .force ihu huv fun w huw hwv => ihall w huw hwv

theorem Black.of_closed {G : SimpleGraph V} {S F : Set V} {v : V}
    (hSF : S ⊆ F)
    (hF : ∀ u v, u ∈ F → G.Adj u v →
      (∀ w, G.Adj u w → w ≠ v → w ∈ F) → v ∈ F)
    (hv : Black G S v) : v ∈ F := by
  induction hv with
  | initial hv => exact hSF hv
  | force hu huv hall ihu ihall => exact hF _ _ ihu huv ihall

/-- A fort has no outside vertex with exactly one neighbor in it. -/
def IsFort (G : SimpleGraph V) (F : Set V) : Prop :=
  ∀ u, u ∉ F → ∀ v, G.Adj u v → v ∈ F →
    ∃ w, G.Adj u w ∧ w ∈ F ∧ w ≠ v

/-- No forcing derivation can enter a fort disjoint from its initial set. -/
theorem Black.not_mem_fort {G : SimpleGraph V} {S F : Set V}
    (hF : IsFort G F) (hSF : Disjoint S F) {v : V}
    (hv : Black G S v) : v ∉ F := by
  induction hv with
  | initial hv => exact Set.disjoint_left.mp hSF hv
  | @force u v hu huv hall ihu ihall =>
      intro hvF
      obtain ⟨w, huw, hwF, hwv⟩ := hF u ihu v huv hvF
      exact ihall w huw hwv hwF

theorem IsZeroForcing.meets_fort {G : SimpleGraph V} {S F : Set V}
    (hS : IsZeroForcing G S) (hF : IsFort G F) (hne : F.Nonempty) :
    ¬ Disjoint S F := by
  intro hd
  obtain ⟨v, hv⟩ := hne
  exact (hS v).not_mem_fort hF hd hv

/-- A graph isomorphism transports the entire forcing closure. -/
theorem Black.transport {G : SimpleGraph V} {H : SimpleGraph W}
    (e : V ≃ W) (he : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v))
    {S : Set V} {v : V} (hv : Black G S v) :
    Black H (e '' S) (e v) := by
  induction hv with
  | initial hv => exact .initial ⟨_, hv, rfl⟩
  | @force u v hu huv hall ihu ihall =>
      apply Black.force ihu ((he u v).mp huv)
      intro w huw hwv
      let x := e.symm w
      have hex : e x = w := e.apply_symm_apply w
      have hux : G.Adj u x := (he u x).mpr (by simpa [hex] using huw)
      have hxv : x ≠ v := by
        intro h
        apply hwv
        rw [← hex, h]
      simpa [hex] using ihall x hux hxv

/-- A predicate constant across selected edges is constant on a connected initial set. -/
theorem connected_induce_mem_iff {G : SimpleGraph V} {S F : Set V}
    (hS : (G.induce S).Connected)
    (hedge : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → (u ∈ F ↔ v ∈ F))
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) : (u ∈ F ↔ v ∈ F) := by
  have hwalk : ∀ {a b : S}, (G.induce S).Walk a b → (a.val ∈ F ↔ b.val ∈ F) := by
    intro a b w
    induction w with
    | nil => exact Iff.rfl
    | @cons a b c hab walk ih =>
        exact (hedge a.val a.property b.val b.property hab).trans ih
  exact hwalk (Classical.choice (hS ⟨u, hu⟩ ⟨v, hv⟩))

end TreeForcing
