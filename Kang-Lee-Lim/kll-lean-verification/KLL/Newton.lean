import Mathlib

namespace KLL
open Polynomial

/-- Coefficients are nonnegative. -/
def CoeffNN (p : ℝ[X]) : Prop := ∀ n, 0 ≤ p.coeff n

/-- Every two by two Toeplitz coefficient minor is nonnegative. -/
def CoeffPF2 (p : ℝ[X]) : Prop :=
  ∀ i j : ℕ, i ≤ j → p.coeff i * p.coeff (j+1) ≤ p.coeff (i+1) * p.coeff j

/-- Ordinary coefficient log-concavity, including the zero tail. -/
def CoeffLC (p : ℝ[X]) : Prop :=
  ∀ n : ℕ, p.coeff n * p.coeff (n+2) ≤ p.coeff (n+1)^2

lemma CoeffPF2.logConcave {p : ℝ[X]} (h : CoeffPF2 p) : CoeffLC p := by
  intro n
  simpa [pow_two, Nat.add_assoc] using h n (n+1) (Nat.le_succ n)

lemma coeffPF2_C (a : ℝ) : CoeffPF2 (C a) := by
  intro i j hij
  cases i <;> simp

lemma coeffNN_C {a : ℝ} (ha : 0 ≤ a) : CoeffNN (C a) := by
  intro n
  cases n <;> simpa using ha

private noncomputable def lin (r : ℝ) (p : ℝ[X]) := C r * p + X * p

private lemma lin_zero (r : ℝ) (p : ℝ[X]) : (lin r p).coeff 0 = r * p.coeff 0 := by
  simp [lin]

private lemma lin_succ (r : ℝ) (p : ℝ[X]) (n : ℕ) :
    (lin r p).coeff (n+1) = r * p.coeff (n+1) + p.coeff n := by
  simp [lin]

lemma coeffNN_lin {p : ℝ[X]} (hp : CoeffNN p) {r : ℝ} (hr : 0 ≤ r) :
    CoeffNN ((X+C r)*p) := by
  have heq : (X+C r)*p = lin r p := by simp [lin, add_mul, add_comm]
  rw [heq]
  intro n
  cases n with
  | zero => rw [lin_zero]; exact mul_nonneg hr (hp 0)
  | succ n => rw [lin_succ]; exact add_nonneg (mul_nonneg hr (hp _)) (hp _)

lemma coeffPF2_lin {p : ℝ[X]} (hp : CoeffNN p) (hpf : CoeffPF2 p)
    {r : ℝ} (hr : 0 ≤ r) : CoeffPF2 ((X+C r)*p) := by
  have heq : (X+C r)*p = lin r p := by simp [lin, add_mul, add_comm]
  rw [heq]
  intro i j hij
  rcases eq_or_lt_of_le hij with he | hlt
  · subst j; exact le_of_eq (mul_comm _ _)
  cases i with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      rw [lin_zero, lin_succ, lin_succ, lin_succ]
      have h1 := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr (hpf 0 (j+1) (by omega)))
      have h2 := mul_nonneg hr (mul_nonneg (hp 1) (hp j))
      have h3 := mul_nonneg (hp 0) (hp j)
      nlinarith
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [lin_succ]
      have h1 := mul_nonneg (sq_nonneg r)
        (sub_nonneg.mpr (hpf (i+1) (j+1) (by omega)))
      have h2 := hpf i j (by omega)
      have h3 := mul_nonneg hr (add_nonneg
        (sub_nonneg.mpr (hpf (i+1) j (by omega)))
        (sub_nonneg.mpr (hpf i (j+1) (by omega))))
      nlinarith

lemma coeffPF2_C_mul {p : ℝ[X]} (hp : CoeffPF2 p) (a : ℝ) :
    CoeffPF2 (C a*p) := by
  intro i j hij
  simp only [coeff_C_mul]
  have h := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr (hp i j hij))
  nlinarith

lemma product_negative_roots_pf2 (s : Multiset ℝ) (hs : ∀ r ∈ s, r ≤ 0) :
    CoeffNN ((s.map (fun r => X-C r)).prod) ∧
    CoeffPF2 ((s.map (fun r => X-C r)).prod) := by
  induction s using Multiset.induction_on with
  | empty =>
    simpa using And.intro (coeffNN_C (a := 1) (by norm_num)) (coeffPF2_C 1)
  | @cons a s ih =>
    have ha : a ≤ 0 := hs a (by simp)
    have ht := ih (fun r hr => hs r (by simp [hr]))
    have hf : X-C a = (X+C (-a) : ℝ[X]) := by simp [sub_eq_add_neg]
    simpa [hf] using And.intro (coeffNN_lin ht.1 (neg_nonneg.mpr ha))
      (coeffPF2_lin ht.1 ht.2 (neg_nonneg.mpr ha))

lemma eval_pos_of_nonneg_coeffs {p : ℝ[X]} (hp : CoeffNN p)
    (hc : 0 < p.coeff 0) {x : ℝ} (hx : 0 ≤ x) : 0 < p.eval x := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  apply Finset.sum_pos'
  · intro i hi
    exact mul_nonneg (hp i) (pow_nonneg hx i)
  · refine ⟨0, ?_, ?_⟩
    · exact Polynomial.mem_support_iff.mpr (ne_of_gt hc)
    · simpa using hc

/-- Real-rootedness plus nonnegative coefficients implies ordinary coefficient
log-concavity. This proves the needed Newton consequence without any axiom. -/
theorem coeffLC_of_realRooted {p : ℝ[X]}
    (hp : CoeffNN p) (hc : 0 < p.coeff 0)
    (hreal : ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0) : CoeffLC p := by
  have hs : p.Splits := by
    apply Polynomial.Splits.of_splits_map_of_injective
      (i := algebraMap ℝ ℂ) Complex.ofReal_injective
      (IsAlgClosed.splits (p.map (algebraMap ℝ ℂ)))
    intro z hz
    have he : Polynomial.aeval z p = 0 := by
      simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using
        (Polynomial.isRoot_of_mem_roots hz)
    refine ⟨z.re, ?_⟩
    apply Complex.ext
    · simp
    · simpa using (hreal z he).symm
  have hr : ∀ r ∈ p.roots, r ≤ 0 := by
    intro r hr
    have he := Polynomial.isRoot_of_mem_roots hr
    by_contra hn
    have hpos := eval_pos_of_nonneg_coeffs hp hc (le_of_lt (lt_of_not_ge hn))
    exact (ne_of_gt hpos) he
  rw [hs.eq_prod_roots]
  exact (coeffPF2_C_mul (product_negative_roots_pf2 p.roots hr).2 _).logConcave

end KLL
