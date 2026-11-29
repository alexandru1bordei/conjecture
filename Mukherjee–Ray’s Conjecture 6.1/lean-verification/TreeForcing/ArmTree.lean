import TreeForcing.GraphArms

namespace TreeForcing.ArmModel
open SimpleGraph
variable {p : ℕ} (M : ArmModel p)

/-- Without vertices further out on this arm, its current vertex has at most one neighbor. -/
theorem arm_adj_unique_below (H : SimpleGraph (Fin M.coreSize))
    (S : Set M.Vertex) (i : Fin p) (k : Fin (M.length i))
    (hNo : ∀ l : Fin (M.length i), k.val < l.val → Sum.inr ⟨i, l⟩ ∉ S)
    {u v : M.Vertex} (hu : u ∈ S) (hv : v ∈ S)
    (hku : (M.armGraph H).Adj (.inr ⟨i, k⟩) u)
    (hkv : (M.armGraph H).Adj (.inr ⟨i, k⟩) v) : u = v := by
  cases u with
  | inl u =>
      change u = M.attach i ∧ k.val = 0 at hku
      cases v with
      | inl v =>
          change v = M.attach i ∧ k.val = 0 at hkv
          exact congrArg Sum.inl (hku.1.trans hkv.1.symm)
      | inr v =>
          rcases v with ⟨j, l⟩
          change i = j ∧ (k.val + 1 = l.val ∨ l.val + 1 = k.val) at hkv
          obtain ⟨rfl, hkl⟩ := hkv
          have hh : k.val < l.val := by rcases hkl with h | h <;> omega
          exact (hNo l hh hv).elim
  | inr u =>
      rcases u with ⟨j, l⟩
      change i = j ∧ (k.val + 1 = l.val ∨ l.val + 1 = k.val) at hku
      obtain ⟨rfl, hkl⟩ := hku
      have hback : l.val + 1 = k.val := by
        rcases hkl with h | h
        · exact (hNo l (by omega) hu).elim
        · exact h
      cases v with
      | inl v =>
          change v = M.attach i ∧ k.val = 0 at hkv
          omega
      | inr v =>
          rcases v with ⟨j, m⟩
          change i = j ∧ (k.val + 1 = m.val ∨ m.val + 1 = k.val) at hkv
          obtain ⟨rfl, hkm⟩ := hkv
          have hback' : m.val + 1 = k.val := by
            rcases hkm with h | h
            · exact (hNo m (by omega) hv).elim
            · exact h
          have hlm : l = m := Fin.ext (by omega)
          cases hlm
          rfl

/-- A cycle in a core-and-arm graph cannot visit an arm. -/
theorem cycle_not_mem_arm (H : SimpleGraph (Fin M.coreSize))
    {v : M.Vertex} (q : (M.armGraph H).Walk v v) (hq : q.IsCycle)
    (i : Fin p) (k : Fin (M.length i)) : Sum.inr ⟨i, k⟩ ∉ q.support := by
  classical
  have hn : ∀ n : ℕ, ∀ k : Fin (M.length i), M.length i - 1 - k.val = n →
      Sum.inr ⟨i, k⟩ ∉ q.support := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro k hkn hk
        let r := q.rotate (.inr ⟨i, k⟩) hk
        have hr : r.IsCycle := (Walk.isCycle_rotate hk).mpr hq
        have hNo : ∀ l : Fin (M.length i), k.val < l.val →
            Sum.inr ⟨i, l⟩ ∉ {x : M.Vertex | x ∈ r.support} := by
          intro l hkl hl
          have hlt : M.length i - 1 - l.val < n := by omega
          have hnot := ih (M.length i - 1 - l.val) hlt l rfl
          apply hnot
          exact (q.mem_support_rotate_iff (.inr ⟨i, k⟩) hk).mp hl
        have heq := M.arm_adj_unique_below H {x : M.Vertex | x ∈ r.support} i k hNo
          (r.getVert_mem_support 1) (r.getVert_mem_support (r.length - 1))
          (r.adj_snd hr.not_nil) (r.adj_penultimate hr.not_nil).symm
        exact hr.snd_ne_penultimate heq
  exact hn (M.length i - 1 - k.val) k rfl

def coreEmbedding (H : SimpleGraph (Fin M.coreSize)) : H ↪g M.armGraph H where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

theorem armGraph_isAcyclic (H : SimpleGraph (Fin M.coreSize)) (hH : H.IsAcyclic) :
    (M.armGraph H).IsAcyclic := by
  classical
  intro v q hq
  let C : Set M.Vertex := Set.range (Sum.inl : Fin M.coreSize → M.Vertex)
  have hcore : ∀ x ∈ q.support, x ∈ C := by
    intro x hx
    cases x with
    | inl u => exact ⟨u, rfl⟩
    | inr x =>
        rcases x with ⟨i, k⟩
        exact (M.cycle_not_mem_arm H q hq i k hx).elim
  have hacyc : ((M.armGraph H).induce C).IsAcyclic :=
    (M.coreEmbedding H).isoInduceRange.isAcyclic_iff.mp hH
  exact hacyc (q.induce C hcore) ((Walk.isCycle_induce).mpr hq)

theorem armGraph_connected (H : SimpleGraph (Fin M.coreSize)) (hH : H.Connected) :
    (M.armGraph H).Connected := by
  have h := M.prefixSet_connected H hH M.length
  have hset : M.prefixSet M.length = Set.univ := by
    ext v
    cases v with
    | inl u => change True ↔ True; rfl
    | inr v =>
        rcases v with ⟨i, k⟩
        change k.val < M.length i ↔ True
        exact iff_true_intro k.isLt
  rw [hset] at h
  exact (SimpleGraph.induceUnivIso (M.armGraph H)).connected_iff.mp h

theorem armGraph_isTree (H : SimpleGraph (Fin M.coreSize)) (hH : H.IsTree) :
    (M.armGraph H).IsTree :=
  ⟨M.armGraph_connected H hH.connected, M.armGraph_isAcyclic H hH.isAcyclic⟩

end TreeForcing.ArmModel
