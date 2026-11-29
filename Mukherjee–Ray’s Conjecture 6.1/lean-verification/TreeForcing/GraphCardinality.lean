import TreeForcing.GraphArms
import TreeForcing.LowCounts
import Mathlib.SetTheory.Cardinal.Finite

namespace TreeForcing.ArmModel

open scoped BigOperators

variable {p : ℕ} (M : ArmModel p)

theorem vertex_card : Nat.card M.Vertex = M.order := by
  simp [Vertex, order]

def armParent (i : Fin p) (k : Fin (M.length i)) : M.Vertex :=
  if hk : k.val = 0 then .inl (M.attach i)
  else .inr ⟨i, ⟨k.val - 1, by omega⟩⟩

theorem armParent_adj (H : SimpleGraph (Fin M.coreSize))
    (i : Fin p) (k : Fin (M.length i)) :
    (M.armGraph H).Adj (.inr ⟨i, k⟩) (M.armParent i k) := by
  by_cases hk : k.val = 0
  · simp [armParent, hk, armGraph, armAdj]
  · simp [armParent, hk, armGraph, armAdj]
    omega

theorem endpoint_neighbor_unique (H : SimpleGraph (Fin M.coreSize))
    (i : Fin p) (k : Fin (M.length i)) (hlast : k.val + 1 = M.length i)
    (w : M.Vertex) (hw : (M.armGraph H).Adj (.inr ⟨i, k⟩) w) :
    w = M.armParent i k := by
  cases w with
  | inl u =>
      change u = M.attach i ∧ k.val = 0 at hw
      simp [armParent, hw.2, hw.1]
      rfl
  | inr w =>
      rcases w with ⟨j, l⟩
      change i = j ∧ (k.val + 1 = l.val ∨ l.val + 1 = k.val) at hw
      obtain ⟨rfl, hval⟩ := hw
      have hprev : l.val + 1 = k.val := by rcases hval with h | h <;> omega
      have hk : k.val ≠ 0 := by omega
      simp only [armParent, hk, ↓reduceDIte]
      apply congrArg Sum.inr
      apply congrArg (Sigma.mk i)
      apply Fin.ext
      simp only
      omega

theorem arm_leaf_iff (H : SimpleGraph (Fin M.coreSize))
    (i : Fin p) (k : Fin (M.length i)) :
    Nat.card {w : M.Vertex // (M.armGraph H).Adj (.inr ⟨i, k⟩) w} = 1 ↔
      k.val + 1 = M.length i := by
  constructor
  · intro hcard
    by_contra hlast
    have hn : k.val + 1 < M.length i := by omega
    let next : Fin (M.length i) := ⟨k.val + 1, hn⟩
    have hnext : (M.armGraph H).Adj (.inr ⟨i, k⟩) (.inr ⟨i, next⟩) :=
      ⟨rfl, Or.inl rfl⟩
    have hu := (Nat.card_eq_one_iff_unique.mp hcard).1
    have heq := congrArg Subtype.val (hu.elim
      (⟨M.armParent i k, M.armParent_adj H i k⟩ :
        {w : M.Vertex // (M.armGraph H).Adj (.inr ⟨i, k⟩) w})
      ⟨.inr ⟨i, next⟩, hnext⟩)
    by_cases hk : k.val = 0
    · simp [armParent, hk] at heq
    · simp only [armParent, hk, ↓reduceDIte] at heq
      have hev := congrArg (fun v : Σ i : Fin p, Fin (M.length i) => v.2.val)
        (Sum.inr.inj heq)
      dsimp [next] at hev
      omega
  · intro hlast
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨?_⟩, ⟨⟨M.armParent i k, M.armParent_adj H i k⟩⟩⟩
    intro u v
    apply Subtype.ext
    exact (M.endpoint_neighbor_unique H i k hlast u.val u.property).trans
      (M.endpoint_neighbor_unique H i k hlast v.val v.property).symm

def leafEquiv (H : SimpleGraph (Fin M.coreSize))
    (hcore : ∀ u : Fin M.coreSize,
      Nat.card {w : M.Vertex // (M.armGraph H).Adj (.inl u) w} ≠ 1) :
    {v : M.Vertex // Nat.card {w : M.Vertex // (M.armGraph H).Adj v w} = 1} ≃ Fin p where
  toFun v := by
    rcases v with ⟨v, hv⟩
    cases v with
    | inl u => exact False.elim (hcore u hv)
    | inr v => exact v.1
  invFun i := ⟨.inr ⟨i, ⟨M.length i - 1, by have := M.length_pos i; omega⟩⟩,
    (M.arm_leaf_iff H i _).2 (by have := M.length_pos i; simp only; omega)⟩
  left_inv v := by
    rcases v with ⟨v, hv⟩
    cases v with
    | inl u => exact False.elim (hcore u hv)
    | inr v =>
        rcases v with ⟨i, k⟩
        have hk := (M.arm_leaf_iff H i k).1 hv
        apply Subtype.ext
        apply congrArg Sum.inr
        apply congrArg (Sigma.mk i)
        apply Fin.ext
        simp only
        omega
  right_inv i := rfl

theorem graphLeafCount_eq (H : SimpleGraph (Fin M.coreSize))
    (hcore : ∀ u : Fin M.coreSize,
      Nat.card {w : M.Vertex // (M.armGraph H).Adj (.inl u) w} ≠ 1) :
    TreeForcing.graphLeafCount (M.armGraph H) = p := by
  unfold TreeForcing.graphLeafCount
  rw [Nat.card_congr (M.leafEquiv H hcore)]
  simp

def coreNeighborEquiv (H : SimpleGraph (Fin M.coreSize)) (u : Fin M.coreSize) :
    {w : M.Vertex // (M.armGraph H).Adj (.inl u) w} ≃
      ({v : Fin M.coreSize // H.Adj u v} ⊕ {i : Fin p // M.attach i = u}) where
  toFun w := by
    rcases w with ⟨w, hw⟩
    cases w with
    | inl v => exact .inl ⟨v, hw⟩
    | inr w =>
        rcases w with ⟨i, k⟩
        exact .inr ⟨i, hw.1.symm⟩
  invFun w := by
    cases w with
    | inl v => exact ⟨.inl v.val, v.property⟩
    | inr i =>
        exact ⟨.inr ⟨i.val, ⟨0, M.length_pos i.val⟩⟩, i.property.symm, rfl⟩
  left_inv w := by
    rcases w with ⟨w, hw⟩
    cases w with
    | inl v => rfl
    | inr w =>
        rcases w with ⟨i, k⟩
        have hk : k = ⟨0, M.length_pos i⟩ := Fin.ext hw.2
        subst k
        rfl
  right_inv w := by cases w <;> rfl

theorem core_neighbor_card (H : SimpleGraph (Fin M.coreSize)) (u : Fin M.coreSize) :
    Nat.card {w : M.Vertex // (M.armGraph H).Adj (.inl u) w} =
      Nat.card {v : Fin M.coreSize // H.Adj u v} +
        Nat.card {i : Fin p // M.attach i = u} := by
  rw [Nat.card_congr (M.coreNeighborEquiv H u), Nat.card_sum]

set_option backward.isDefEq.respectTransparency false in
theorem star_core_neighbor_card {p : ℕ} (h : Fin p → ℕ)
    (hh : ∀ i, 0 < h i) (u : Fin 1) :
    Nat.card {w : (star h hh).Vertex //
      ((star h hh).armGraph ⊥).Adj (.inl u) w} = p := by
  have hc := core_neighbor_card (star h hh) (⊥ : SimpleGraph (Fin 1)) u
  have hu : u = 0 := Subsingleton.elim _ _
  subst u
  simpa [star] using hc

set_option backward.isDefEq.respectTransparency false in
theorem star_core_neighbor_ge_three {p : ℕ} (hp : 3 ≤ p) (h : Fin p → ℕ)
    (hh : ∀ i, 0 < h i) (u : Fin 1) :
    3 ≤ Nat.card {w : (star h hh).Vertex //
      ((star h hh).armGraph ⊥).Adj (.inl u) w} := by
  rw [star_core_neighbor_card]
  exact hp

theorem three_le_neighbor_card {V : Type*} [Finite V] (G : SimpleGraph V)
    (u a b c : V) (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ Nat.card {w : V // G.Adj u w} := by
  classical
  let f : Fin 3 → {w : V // G.Adj u w} := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩]
  have hf : Function.Injective f := by
    intro i j hij
    have hv := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  simpa using (Nat.card_le_card_of_injective f hf)

theorem double_attach_card_zero {q : ℕ} (h : Fin (2 + q) → ℕ)
    (hh : ∀ i, 0 < h i) :
    Nat.card {i : Fin (2 + q) // (double h hh).attach i = (0 : Fin 2)} = 2 := by
  classical
  have hs : (∑ i : Fin (2 + q),
      (if (double h hh).attach i = (0 : Fin 2) then 1 else 0)) = 2 := by
    rw [Fin.sum_univ_add]
    simp [double]
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hs

theorem double_attach_card_one {q : ℕ} (h : Fin (2 + q) → ℕ)
    (hh : ∀ i, 0 < h i) :
    Nat.card {i : Fin (2 + q) // (double h hh).attach i = (1 : Fin 2)} = q := by
  classical
  have hs : (∑ i : Fin (2 + q),
      (if (double h hh).attach i = (1 : Fin 2) then 1 else 0)) = q := by
    rw [Fin.sum_univ_add]
    simp [double]
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hs

set_option backward.isDefEq.respectTransparency false in
theorem double_core_neighbor_ge_three {q : ℕ} (hq : 2 ≤ q)
    (h : Fin (2 + q) → ℕ) (hh : ∀ i, 0 < h i) (u : Fin 2) :
    3 ≤ Nat.card {w : (double h hh).Vertex //
      ((double h hh).armGraph ⊤).Adj (.inl u) w} := by
  classical
  have heq := core_neighbor_card (double h hh) (⊤ : SimpleGraph (Fin 2)) u
  have hH : Nat.card {v : Fin 2 // (⊤ : SimpleGraph (Fin 2)).Adj u v} = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    constructor
    · constructor
      intro a b
      apply Subtype.ext
      apply Fin.ext
      have hau : u.val ≠ a.val.val := by
        intro he
        exact a.property (Fin.ext he)
      have hbu : u.val ≠ b.val.val := by
        intro he
        exact b.property (Fin.ext he)
      have hu := u.isLt
      have ha := a.val.isLt
      have hb := b.val.isLt
      omega
    · by_cases hu : u = 0
      · refine ⟨⟨1, ?_⟩⟩
        change u ≠ (1 : Fin 2)
        intro he
        have hv := congrArg Fin.val (hu.symm.trans he)
        norm_num at hv
      · exact ⟨⟨0, hu⟩⟩
  calc
    3 ≤ 1 + Nat.card {i : Fin (2 + q) // (double h hh).attach i = u} := by
      by_cases hu : u = 0
      · subst u
        rw [double_attach_card_zero]
      · have hu1 : u = (1 : Fin 2) := by
          apply Fin.ext
          have hul := u.isLt
          have huv : u.val ≠ 0 := by intro he; exact hu (Fin.ext he)
          simp only [Fin.val_one]
          omega
        subst u
        rw [double_attach_card_one]
        omega
    _ = Nat.card {v : Fin 2 // (⊤ : SimpleGraph (Fin 2)).Adj u v} +
        Nat.card {i : Fin (2 + q) // (double h hh).attach i = u} := by rw [hH]
    _ = _ := heq.symm


end TreeForcing.ArmModel
