import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-! Finite arm configurations used by the connected forcing argument.

The predicates below specify actual bounded tuples; no extremal or counting
claim is built into the definition.  The graph interpretation is separate.
-/

namespace TreeForcing

open scoped BigOperators

structure ArmModel (p : ℕ) where
  coreSize : ℕ
  core_pos : 0 < coreSize
  attach : Fin p → Fin coreSize
  length : Fin p → ℕ
  length_pos : ∀ i, 0 < length i

namespace ArmModel

variable {p : ℕ}

def order (M : ArmModel p) : ℕ := M.coreSize + ∑ i, M.length i

def Admissible (M : ArmModel p) (a : Fin p → ℕ) : Prop :=
  (∀ i, a i ≤ M.length i) ∧
    ∀ i j, M.attach i = M.attach j →
      a i = M.length i → a j = M.length j → i = j

def PrefixAdmissible (M : ArmModel p) (s : Fin p → ℕ) : Prop :=
  (∀ i, s i ≤ M.length i) ∧
    ∀ i j, M.attach i = M.attach j → s i = 0 → s j = 0 → i = j

noncomputable def omissionCount (M : ArmModel p) (d : ℕ) : ℕ := by
  classical
  exact Fintype.card {a : Fin p → Fin (d + 1) //
    M.Admissible (fun i => (a i).val) ∧ ∑ i, (a i).val = d}

noncomputable def coefficient (M : ArmModel p) (k : ℕ) : ℕ := by
  classical
  exact Fintype.card {s : Fin p → Fin (k + 1) //
    M.PrefixAdmissible (fun i => (s i).val) ∧
      M.coreSize + ∑ i, (s i).val = k}

def star {p : ℕ} (h : Fin p → ℕ) (hh : ∀ i, 0 < h i) : ArmModel p where
  coreSize := 1
  core_pos := by omega
  attach := fun _ => 0
  length := h
  length_pos := hh

@[simp] theorem star_coreSize (h : Fin p → ℕ) (hh) :
    (star h hh).coreSize = 1 := rfl

@[simp] theorem star_length (h : Fin p → ℕ) (hh) :
    (star h hh).length = h := rfl

@[simp] theorem star_attach (h : Fin p → ℕ) (hh) (i : Fin p) :
    (star h hh).attach i = (0 : Fin 1) := rfl

theorem admissible_complement_iff (M : ArmModel p) (s : Fin p → ℕ)
    (hs : ∀ i, s i ≤ M.length i) :
    M.Admissible (fun i => M.length i - s i) ↔ M.PrefixAdmissible s := by
  constructor
  · intro ha
    refine ⟨hs, ?_⟩
    intro i j hij hi hj
    apply ha.2 i j hij
    · simp [hi]
    · simp [hj]
  · intro hs'
    refine ⟨fun i => Nat.sub_le _ _, ?_⟩
    intro i j hij hi hj
    apply hs'.2 i j hij
    · have hsi := hs i
      change M.length i - s i = M.length i at hi
      omega
    · have hsj := hs j
      change M.length j - s j = M.length j at hj
      omega

theorem prefixAdmissible_complement_iff (M : ArmModel p) (a : Fin p → ℕ)
    (ha : ∀ i, a i ≤ M.length i) :
    M.PrefixAdmissible (fun i => M.length i - a i) ↔ M.Admissible a := by
  constructor
  · intro hs
    refine ⟨ha, ?_⟩
    intro i j hij hi hj
    apply hs.2 i j hij
    · simp [hi]
    · simp [hj]
  · intro ha'
    refine ⟨fun i => Nat.sub_le _ _, ?_⟩
    intro i j hij hi hj
    apply ha'.2 i j hij
    · have hai := ha i
      change M.length i - a i = 0 at hi
      omega
    · have haj := ha j
      change M.length j - a j = 0 at hj
      omega

private def prefixesToOmissions (M : ArmModel p) (d : ℕ) (hd : d ≤ M.order)
    (s : {s : Fin p → Fin (M.order - d + 1) //
      M.PrefixAdmissible (fun i => (s i).val) ∧
        M.coreSize + ∑ i, (s i).val = M.order - d}) :
    {a : Fin p → Fin (d + 1) //
      M.Admissible (fun i => (a i).val) ∧ ∑ i, (a i).val = d} := by
  classical
  let a : Fin p → ℕ := fun i => M.length i - (s.val i).val
  have hsum : (∑ i, a i) + ∑ i, (s.val i).val = ∑ i, M.length i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel (s.property.1.1 i)
  have hsum' : ∑ i, a i = d := by
    have hsize := s.property.2
    unfold order at hd hsize
    omega
  refine ⟨fun i => ⟨a i, ?_⟩, ?_, hsum'⟩
  · have hle : a i ≤ ∑ j, a j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    omega
  · exact (M.admissible_complement_iff _ s.property.1.1).mpr s.property.1

private def omissionsToPrefixes (M : ArmModel p) (d : ℕ) (hd : d ≤ M.order)
    (a : {a : Fin p → Fin (d + 1) //
      M.Admissible (fun i => (a i).val) ∧ ∑ i, (a i).val = d}) :
    {s : Fin p → Fin (M.order - d + 1) //
      M.PrefixAdmissible (fun i => (s i).val) ∧
        M.coreSize + ∑ i, (s i).val = M.order - d} := by
  classical
  let s : Fin p → ℕ := fun i => M.length i - (a.val i).val
  have hsum : (∑ i, s i) + ∑ i, (a.val i).val = ∑ i, M.length i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact Nat.sub_add_cancel (a.property.1.1 i)
  have hsize : M.coreSize + ∑ i, s i = M.order - d := by
    have hsum' := a.property.2
    unfold order at hd ⊢
    omega
  refine ⟨fun i => ⟨s i, ?_⟩, ?_, hsize⟩
  · have hle : s i ≤ ∑ j, s j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
    omega
  · exact (M.prefixAdmissible_complement_iff _ a.property.1.1).mpr a.property.1

/-- Complementing each arm identifies the coefficient of order minus `d`
with the number of admissible omission tuples of total `d`. -/
theorem coefficient_eq_omissionCount (M : ArmModel p) (d : ℕ) (hd : d ≤ M.order) :
    M.coefficient (M.order - d) = M.omissionCount d := by
  classical
  unfold coefficient omissionCount
  apply Fintype.card_congr
  refine
    { toFun := prefixesToOmissions M d hd
      invFun := omissionsToPrefixes M d hd
      left_inv := ?_
      right_inv := ?_ }
  · intro s
    apply Subtype.ext
    funext i
    apply Fin.ext
    change M.length i - (M.length i - (s.val i).val) = (s.val i).val
    have hb : (s.val i).val ≤ M.length i := s.property.1.1 i
    exact Nat.sub_sub_self hb
  · intro a
    apply Subtype.ext
    funext i
    apply Fin.ext
    change M.length i - (M.length i - (a.val i).val) = (a.val i).val
    have hb : (a.val i).val ≤ M.length i := a.property.1.1 i
    exact Nat.sub_sub_self hb

end ArmModel

end TreeForcing
