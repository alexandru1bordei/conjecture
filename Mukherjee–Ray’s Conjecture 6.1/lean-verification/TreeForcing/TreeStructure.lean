import TreeForcing.GraphSemantics
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace TreeForcing

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Reachability with a forbidden vertex, expressed using actual graph walks. -/
def AvoidsReachable (G : SimpleGraph V) (v u w : V) : Prop :=
  ∃ q : G.Walk u w, v ∉ q.support

theorem AvoidsReachable.refl {v u : V} (h : u ≠ v) :
    AvoidsReachable G v u u := by
  exact ⟨.nil, by simpa using h.symm⟩

theorem AvoidsReachable.symm {v u w : V} (h : AvoidsReachable G v u w) :
    AvoidsReachable G v w u := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q.reverse, by simpa using hq⟩

theorem AvoidsReachable.trans {v u w x : V}
    (h : AvoidsReachable G v u w) (h' : AvoidsReachable G v w x) :
    AvoidsReachable G v u x := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨r, hr⟩ := h'
  exact ⟨q.append r, by simpa only [Walk.mem_support_append_iff, not_or] using And.intro hq hr⟩

theorem AvoidsReachable.of_adj {v u w : V}
    (h : G.Adj u w) (hu : u ≠ v) (hw : w ≠ v) :
    AvoidsReachable G v u w := by
  exact ⟨h.toWalk, by simpa using And.intro hu.symm hw.symm⟩

theorem AvoidsReachable.end_ne {v u w : V} (h : AvoidsReachable G v u w) : w ≠ v := by
  obtain ⟨q, hq⟩ := h
  intro hw
  exact hq (hw ▸ q.end_mem_support)

theorem avoids_of_induce_connected {S : Set V} (hS : (G.induce S).Connected)
    {v u w : V} (hv : v ∉ S) (hu : u ∈ S) (hw : w ∈ S) :
    AvoidsReachable G v u w := by
  classical
  let q := (hS ⟨u, hu⟩ ⟨w, hw⟩).some
  let f : G.induce S →g G := ⟨Subtype.val, fun h => h⟩
  refine ⟨q.map f, ?_⟩
  rw [Walk.support_map]
  intro h
  obtain ⟨x, _, hx⟩ := List.mem_map.mp h
  exact hv (hx ▸ x.property)

/-- A connected induced set in a forest contains the unique path between its vertices. -/
theorem path_support_subset_of_induce_connected (hG : G.IsAcyclic)
    {S : Set V} (hS : (G.induce S).Connected)
    {u w : V} (hu : u ∈ S) (hw : w ∈ S)
    (q : G.Walk u w) (hq : q.IsPath) : ∀ x ∈ q.support, x ∈ S := by
  classical
  let r := (hS ⟨u, hu⟩ ⟨w, hw⟩).some.toPath
  let f : G.induce S →g G := ⟨Subtype.val, fun h => h⟩
  have heq : q = (r.val.map f) :=
    congrArg Subtype.val ((hG.subsingleton_path u w).elim
      ⟨q, hq⟩ (r.map f Subtype.val_injective))
  intro x hx
  rw [heq, Walk.support_map] at hx
  obtain ⟨y, _, hy⟩ := List.mem_map.mp hx
  exact hy ▸ y.property

/-- A component away from `v` contains at most one of its neighbors in a forest. -/
theorem neighbor_unique_of_avoids (hG : G.IsAcyclic) {v s a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b)
    (hsa : AvoidsReachable G v s a) (hsb : AvoidsReachable G v s b) : a = b := by
  classical
  obtain ⟨q, hq⟩ := hsa.symm.trans hsb
  let r := q.toPath
  have hvr : v ∉ r.val.support := fun hv => hq (q.support_toPath_subset_support hv)
  have hp : (Walk.cons ha r.val).IsPath := by
    exact r.isPath.cons hvr
  have hh := hG.eq_snd_of_adj_start hp hb (Walk.end_mem_support _)
  simpa using hh.symm

section Finite

variable [Fintype V] [DecidableRel G.Adj]

/-- Every branch vertex is initially present in a connected forcing set of a tree. -/
theorem branch_mem_of_connectedForcing (hG : G.IsAcyclic) {S : Set V}
    (hS : ConnectedForcing G S) {v : V} (hvdeg : 3 ≤ G.degree v) : v ∈ S := by
  classical
  by_contra hv
  obtain ⟨s, hs⟩ := hS.1.nonempty
  let A : Set V := {w | AvoidsReachable G v s w}
  let F : Set V := {w | w ≠ v ∧ w ∉ A}
  have hSA : S ⊆ A := fun w hw => avoids_of_induce_connected hS.1 hv hs hw
  have hdis : Disjoint S F := Set.disjoint_left.mpr fun w hw hwF => hwF.2 (hSA hw)
  have huniq : ∀ {a b}, G.Adj v a → G.Adj v b → a ∈ A → b ∈ A → a = b := by
    intro a b ha hb hsa hsb
    exact neighbor_unique_of_avoids hG ha hb hsa hsb
  have hFort : IsFort G F := by
    intro u hu w huw hw
    by_cases huv : u = v
    · subst u
      by_contra hn
      push Not at hn
      by_cases he : ∃ a, G.Adj v a ∧ a ∈ A
      · obtain ⟨a, hva, ha⟩ := he
        have hsub : G.neighborFinset v ⊆ {w, a} := by
          intro b hb
          have hvb : G.Adj v b := by simpa using hb
          by_cases hbF : b ∈ F
          · have hbw : b = w := hn b hvb hbF
            simp [hbw]
          · have hbA : b ∈ A := by
              by_contra hbA
              exact hbF ⟨hvb.ne', hbA⟩
            have hba : b = a := huniq hvb hva hbA ha
            simp [hba]
        have hc := Finset.card_le_card hsub
        have hc' : G.degree v ≤ 2 := hc.trans (Finset.card_le_two)
        omega
      · have hsub : G.neighborFinset v ⊆ {w} := by
          intro b hb
          have hvb : G.Adj v b := by simpa using hb
          have hbF : b ∈ F := by
            refine ⟨hvb.ne', ?_⟩
            intro hbA
            exact he ⟨b, hvb, hbA⟩
          have hbw : b = w := hn b hvb hbF
          simp [hbw]
        have hc := Finset.card_le_card hsub
        have hc' : G.degree v ≤ 1 := by simpa using hc
        omega
    · have huA : u ∈ A := by
        by_contra huA
        exact hu ⟨huv, huA⟩
      have hwA : w ∈ A := huA.trans (AvoidsReachable.of_adj huw huv hw.1)
      exact (hw.2 hwA).elim
  have hAllA : ∀ w, G.Adj v w → w ∈ A := by
    intro w hvw
    by_contra hwA
    exact (hS.2 w).not_mem_fort hFort hdis ⟨hvw.ne', hwA⟩
  obtain ⟨a, ha⟩ := (G.degree_pos_iff_exists_adj v).mp (by omega)
  have hsub : G.neighborFinset v ⊆ {a} := by
    intro b hb
    have hvb : G.Adj v b := by simpa using hb
    simp [huniq hvb ha (hAllA b hvb) (hAllA a ha)]
  have hc := Finset.card_le_card hsub
  have hc' : G.degree v ≤ 1 := by simpa using hc
  omega

/-- The span of the branch vertices, defined without assuming a decomposition theorem. -/
def branchCore (G : SimpleGraph V) [DecidableRel G.Adj] : Set V :=
  {x | ∃ u w, 3 ≤ G.degree u ∧ 3 ≤ G.degree w ∧
    ∃ q : G.Walk u w, q.IsPath ∧ x ∈ q.support}

theorem branchCore_subset_connectedForcing (hG : G.IsAcyclic) {S : Set V}
    (hS : ConnectedForcing G S) : branchCore G ⊆ S := by
  rintro x ⟨u, w, hu, hw, q, hq, hx⟩
  exact path_support_subset_of_induce_connected hG hS.1
    (branch_mem_of_connectedForcing hG hS hu)
    (branch_mem_of_connectedForcing hG hS hw) q hq x hx

end Finite
end TreeForcing
