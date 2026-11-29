import TreeForcing.ArmModel

namespace TreeForcing.ArmModel

open scoped BigOperators

def balancedLength (p t r : ℕ) (i : Fin p) : ℕ :=
  t + if i.val < r then 1 else 0

theorem balancedLength_options (p t r : ℕ) (i : Fin p) :
    balancedLength p t r i = t ∨ balancedLength p t r i = t + 1 := by
  unfold balancedLength
  split_ifs <;> omega

theorem balancedLength_pos (p t r : ℕ) (ht : 0 < t) (i : Fin p) :
    0 < balancedLength p t r i := by
  unfold balancedLength
  omega

theorem sum_balancedLength (p t r : ℕ) (hr : r ≤ p) :
    (∑ i, balancedLength p t r i) = p * t + r := by
  classical
  have hc : (Finset.univ.filter (fun i : Fin p => i.val < r)).card = r := by
    simpa [Fintype.card_subtype] using (Fintype.card_fin_lt_of_le hr)
  simp [balancedLength, Finset.sum_add_distrib, hc]

/-- Balanced starlike arm data exist for every order and leaf count in the
range used in the nonexistence theorem. -/
theorem exists_balanced (p n : ℕ) (hp : 5 ≤ p) (hn : 2 * p + 1 ≤ n) :
    ∃ B : ArmModel p, B.order = n ∧ B.coreSize = 1 ∧
      ∃ t : ℕ, 2 ≤ t ∧ ∀ i, B.length i = t ∨ B.length i = t + 1 := by
  classical
  let t := (n - 1) / p
  let r := (n - 1) % p
  have hp0 : 0 < p := by omega
  have ht : 2 ≤ t := by
    dsimp [t]
    apply (Nat.le_div_iff_mul_le hp0).2
    omega
  have hr : r < p := Nat.mod_lt _ hp0
  have hdiv : p * t + r = n - 1 := by
    have h := Nat.mod_add_div (n - 1) p
    dsimp [t, r]
    omega
  let h := balancedLength p t r
  have hh : ∀ i, 0 < h i := balancedLength_pos p t r (by omega)
  refine ⟨star h hh, ?_, rfl, t, ht, ?_⟩
  · change 1 + (∑ i, balancedLength p t r i) = n
    rw [sum_balancedLength p t r (by omega), hdiv]
    omega
  · exact balancedLength_options p t r

end TreeForcing.ArmModel
