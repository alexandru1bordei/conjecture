import Mathlib

namespace KLL
open Polynomial Complex

/-- The polynomial pairs obtained from positive constants by the corridor updates. -/
inductive UVPair : ℝ[X] → ℝ[X] → Prop
  | initial (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : UVPair (C a) (C b)
  | upper {f g : ℝ[X]} : UVPair f g → UVPair (f + g) g
  | lower {f g : ℝ[X]} : UVPair f g → UVPair f (X * f + g)

/-- A real polynomial has no zero in the open complex upper half-plane. -/
def UpperStable (p : ℝ[X]) : Prop :=
  ∀ z : ℂ, 0 < z.im → aeval z p ≠ 0

/-- Every complex zero of a real polynomial is real. -/
def RealRooted (p : ℝ[X]) : Prop :=
  ∀ z : ℂ, aeval z p = 0 → z.im = 0

/-- Coefficient nonnegativity is stated for every index, including beyond the degree. -/
def NonnegCoeffs (p : ℝ[X]) : Prop := ∀ n : ℕ, 0 ≤ p.coeff n

private def GoodPair (f g : ℂ) : Prop :=
  f ≠ 0 ∧ (0 < (g / f).im ∨ ∃ c : ℝ, 0 < c ∧ g / f = (c : ℂ))

private lemma upper_mobius_im {h : ℂ} (hh : 0 < h.im) :
    0 < (h / (1 + h)).im := by
  have hn : 1 + h ≠ 0 := by
    intro he
    have := congrArg Complex.im he
    simp at this
    linarith
  rw [Complex.div_im, ← sub_div]
  have hp : 0 < Complex.normSq (1 + h) := Complex.normSq_pos.mpr hn
  apply div_pos _ hp
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
  nlinarith

private lemma GoodPair.upper {f g : ℂ} (h : GoodPair f g) : GoodPair (f + g) g := by
  rcases h with ⟨hf, hh | ⟨c, hc, hh⟩⟩
  · have hsum : f + g ≠ 0 := by
      intro he
      have hg : g = -f := by linear_combination he
      rw [hg, neg_div, div_self hf] at hh
      norm_num at hh
    refine ⟨hsum, Or.inl ?_⟩
    have heq : g / (f + g) = (g / f) / (1 + g / f) := by
      field_simp
    rw [heq]
    exact upper_mobius_im hh
  · have hsum : f + g ≠ 0 := by
      intro he
      have hg : g = -f := by linear_combination he
      rw [hg, neg_div, div_self hf] at hh
      have := congrArg Complex.re hh
      simp at this
      linarith
    refine ⟨hsum, Or.inr ⟨c / (1 + c), div_pos hc (by linarith), ?_⟩⟩
    have heq : g / (f + g) = (g / f) / (1 + g / f) := by
      field_simp
    rw [heq, hh]
    push_cast
    rfl

private lemma GoodPair.lower {f g z : ℂ} (h : GoodPair f g) (hz : 0 < z.im) :
    GoodPair f (z * f + g) := by
  refine ⟨h.1, Or.inl ?_⟩
  have heq : (z * f + g) / f = z + g / f := by
    field_simp [h.1]
  rw [heq, Complex.add_im]
  rcases h.2 with hh | ⟨c, hc, hh⟩
  · linarith
  · rw [hh]
    simp
    exact hz

private lemma UVPair.good {f g : ℝ[X]} (h : UVPair f g) (z : ℂ) (hz : 0 < z.im) :
    GoodPair (aeval z f) (aeval z g) := by
  induction h with
  | initial a b ha hb =>
      simp only [aeval_C]
      refine ⟨Complex.ofReal_ne_zero.mpr (ne_of_gt ha), Or.inr ⟨b / a, div_pos hb ha, ?_⟩⟩
      push_cast
      rfl
  | upper h ih => simpa only [map_add] using ih.upper
  | lower h ih => simpa only [map_add, map_mul, aeval_X] using ih.lower hz

private lemma GoodPair.left_nonzero {f g : ℂ} (h : GoodPair f g)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    (a : ℂ) * f + (b : ℂ) * g ≠ 0 := by
  have heq : (a : ℂ) * f + (b : ℂ) * g = f * ((a : ℂ) + (b : ℂ) * (g / f)) := by
    field_simp [h.1]
  rw [heq]
  apply mul_ne_zero h.1
  rcases h.2 with hh | ⟨c, hc, hh⟩
  · by_cases hb0 : b = 0
    · simp [hb0, ne_of_gt ha]
    · intro he
      have hi := congrArg Complex.im he
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.zero_im, zero_mul, add_zero, zero_add] at hi
      have : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      nlinarith
  · rw [hh]
    have hp : 0 < a + b * c := by positivity
    exact_mod_cast ne_of_gt hp

private lemma GoodPair.right_nonzero {f g z : ℂ} (h : GoodPair f g)
    (hz : 0 < z.im) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (a : ℂ) * z * f + (b : ℂ) * g ≠ 0 := by
  have heq : (a : ℂ) * z * f + (b : ℂ) * g =
      f * ((a : ℂ) * z + (b : ℂ) * (g / f)) := by
    field_simp [h.1]
  rw [heq]
  apply mul_ne_zero h.1
  rcases h.2 with hh | ⟨c, hc, hh⟩
  · intro he
    have hi := congrArg Complex.im he
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.zero_im, zero_mul, add_zero] at hi
    have : 0 ≤ a * z.im := mul_nonneg ha (le_of_lt hz)
    nlinarith
  · rw [hh]
    by_cases ha0 : a = 0
    · simp only [ha0, Complex.ofReal_zero, zero_mul, zero_add]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hb))
        (Complex.ofReal_ne_zero.mpr (ne_of_gt hc))
    · intro he
      have hi := congrArg Complex.im he
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.zero_im, zero_mul, mul_zero, add_zero] at hi
      have : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith

theorem UVPair.left_output_upperStable {f g : ℝ[X]} (h : UVPair f g)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    UpperStable (C a * f + C b * g) := by
  intro z hz
  simpa [map_add, map_mul, aeval_C] using (h.good z hz).left_nonzero ha hb

theorem UVPair.right_output_upperStable {f g : ℝ[X]} (h : UVPair f g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    UpperStable (C a * X * f + C b * g) := by
  intro z hz
  simpa [map_add, map_mul, aeval_C, aeval_X] using
    (h.good z hz).right_nonzero hz ha hb

theorem UpperStable.realRooted {p : ℝ[X]} (h : UpperStable p) : RealRooted p := by
  intro z hz
  by_contra hi
  rcases lt_or_gt_of_ne hi with hi | hi
  · have hconj : aeval (starRingEnd ℂ z) p = 0 := by
      rw [Polynomial.aeval_conj]
      simp [hz]
    exact h (starRingEnd ℂ z) (by simpa using neg_pos.mpr hi) hconj
  · exact h z hi hz

theorem UVPair.left_output_realRooted {f g : ℝ[X]} (h : UVPair f g)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    RealRooted (C a * f + C b * g) :=
  (h.left_output_upperStable ha hb).realRooted

theorem UVPair.right_output_realRooted {f g : ℝ[X]} (h : UVPair f g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    RealRooted (C a * X * f + C b * g) :=
  (h.right_output_upperStable ha hb).realRooted

theorem nonnegCoeffs_C {a : ℝ} (ha : 0 ≤ a) : NonnegCoeffs (C a) := by
  intro n
  by_cases hn : n = 0
  · simp [hn, ha]
  · simp [Polynomial.coeff_C, hn]

theorem NonnegCoeffs.add {f g : ℝ[X]} (hf : NonnegCoeffs f) (hg : NonnegCoeffs g) :
    NonnegCoeffs (f + g) := by
  intro n
  simpa only [coeff_add] using add_nonneg (hf n) (hg n)

theorem NonnegCoeffs.C_mul {f : ℝ[X]} (hf : NonnegCoeffs f) {a : ℝ} (ha : 0 ≤ a) :
    NonnegCoeffs (C a * f) := by
  intro n
  simpa only [coeff_C_mul] using mul_nonneg ha (hf n)

theorem NonnegCoeffs.X_mul {f : ℝ[X]} (hf : NonnegCoeffs f) :
    NonnegCoeffs (X * f) := by
  intro n
  cases n with
  | zero => simp
  | succ n => simpa only [coeff_X_mul] using hf n

theorem UVPair.nonnegCoeffs {f g : ℝ[X]} (h : UVPair f g) :
    NonnegCoeffs f ∧ NonnegCoeffs g := by
  induction h with
  | initial a b ha hb => exact ⟨nonnegCoeffs_C ha.le, nonnegCoeffs_C hb.le⟩
  | upper h ih => exact ⟨ih.1.add ih.2, ih.2⟩
  | lower h ih => exact ⟨ih.1, ih.1.X_mul.add ih.2⟩

theorem UVPair.constant_pos {f g : ℝ[X]} (h : UVPair f g) :
    0 < f.coeff 0 ∧ 0 < g.coeff 0 := by
  induction h with
  | initial a b ha hb => simpa using And.intro ha hb
  | upper h ih => exact ⟨by simpa using add_pos ih.1 ih.2, ih.2⟩
  | lower h ih => exact ⟨ih.1, by simpa using ih.2⟩

theorem UVPair.left_output_nonnegCoeffs {f g : ℝ[X]} (h : UVPair f g)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    NonnegCoeffs (C a * f + C b * g) :=
  (h.nonnegCoeffs.1.C_mul ha.le).add (h.nonnegCoeffs.2.C_mul hb)

theorem UVPair.right_output_nonnegCoeffs {f g : ℝ[X]} (h : UVPair f g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    NonnegCoeffs (C a * X * f + C b * g) := by
  rw [mul_assoc]
  exact (h.nonnegCoeffs.1.X_mul.C_mul ha).add (h.nonnegCoeffs.2.C_mul hb.le)

theorem UVPair.left_output_constant_pos {f g : ℝ[X]} (h : UVPair f g)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 < (C a * f + C b * g).coeff 0 := by
  simp only [coeff_add, coeff_C_mul]
  exact add_pos_of_pos_of_nonneg (mul_pos ha h.constant_pos.1)
    (mul_nonneg hb h.constant_pos.2.le)

theorem UVPair.right_output_constant_pos {f g : ℝ[X]} (h : UVPair f g)
    {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 < b) :
    0 < (C a * X * f + C b * g).coeff 0 := by
  simpa only [coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero, zero_add]
    using mul_pos hb h.constant_pos.2

theorem NonnegCoeffs.eval_pos {p : ℝ[X]} (hp : NonnegCoeffs p)
    (h0 : 0 < p.coeff 0) {x : ℝ} (hx : 0 ≤ x) : 0 < p.eval x := by
  rw [Polynomial.eval_eq_sum_range]
  apply Finset.sum_pos'
  · intro i hi
    exact mul_nonneg (hp i) (pow_nonneg hx i)
  · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by simpa using h0⟩

theorem NonnegCoeffs.real_root_neg {p : ℝ[X]} (hp : NonnegCoeffs p)
    (h0 : 0 < p.coeff 0) {x : ℝ} (hx : p.eval x = 0) : x < 0 := by
  by_contra hn
  have hpos := hp.eval_pos h0 (le_of_not_gt hn)
  rw [hx] at hpos
  exact lt_irrefl _ hpos

theorem RealRooted.root_re_neg {p : ℝ[X]} (hr : RealRooted p)
    (hp : NonnegCoeffs p) (h0 : 0 < p.coeff 0) {z : ℂ}
    (hz : aeval z p = 0) : z.re < 0 := by
  have hi := hr z hz
  have he : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [hi]
  have hx : p.eval z.re = 0 := by
    rw [he] at hz
    have hreal : aeval (z.re : ℂ) p = ((p.eval z.re : ℝ) : ℂ) := by
      simpa [RCLike.ofReal] using (Polynomial.aeval_ofReal (K := ℂ) p z.re)
    rw [hreal] at hz
    exact_mod_cast hz
  exact hp.real_root_neg h0 hx

end KLL
