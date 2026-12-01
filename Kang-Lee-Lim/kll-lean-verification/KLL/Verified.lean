import KLL.Ptolemy
import KLL.Newton

/-!
# Uniform polygon coefficient theorem

The statements quantify over arbitrary polygon triangulations and interval
cuts. The reduction to a corridor word is a proved theorem in `Ptolemy`,
not a premise of these results.
-/
namespace KLL
open Polynomial

theorem negative_roots_of_realRooted {p : ℝ[X]} (hp : NonnegCoeffs p)
    (hc : 0 < p.coeff 0) (hreal : RealRooted p) :
    ∀ z : ℂ, aeval z p = 0 → z.im = 0 ∧ z.re < 0 := by
  intro z hz
  have him := hreal z hz
  refine ⟨him, ?_⟩
  have hzeq : (z.re : ℂ) = z := by
    apply Complex.ext <;> simp [him]
  have he : p.eval z.re = 0 := by
    have hz' : aeval (z.re : ℂ) p = 0 := by simpa [hzeq] using hz
    change p.eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) z.re) = 0 at hz'
    rw [Polynomial.eval₂_at_apply] at hz'
    exact (algebraMap ℝ ℂ).injective (by simpa using hz')
  by_contra hn
  have hpos := eval_pos_of_nonneg_coeffs hp hc (le_of_not_gt hn)
  exact (ne_of_gt hpos) he

/-- Log-concavity for the actual recursively triangulated polygon polynomial.
There is no hypothesis asserting a decomposition or a root property. -/
theorem ptolemy_disk_logConcavity {n : ℕ} (T : Triangulation 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) :
    CoeffLC (T.cPolynomial lo hi b hb0 hbn) := by
  obtain ⟨hr, hn, hc⟩ := T.cPolynomial_properties lo hi b hb0 hbn
  exact coeffLC_of_realRooted hn hc hr

/-- The stronger real-rootedness statement, including strict negativity. -/
theorem ptolemy_disk_negativeRoots {n : ℕ} (T : Triangulation 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) :
    ∀ z : ℂ, aeval z (T.cPolynomial lo hi b hb0 hbn) = 0 →
      z.im = 0 ∧ z.re < 0 := by
  obtain ⟨hr, hn, hc⟩ := T.cPolynomial_properties lo hi b hb0 hbn
  exact negative_roots_of_realRooted hn hc hr

end KLL

namespace KLL
open Polynomial

/-- A coefficient polynomial is uniquely determined by its positive-real
specializations; no finite numerical samples are used in this theorem. -/
theorem polynomial_eq_of_positive_evals (p q : ℝ[X])
    (h : ∀ x : ℝ, 0 < x → p.eval x = q.eval x) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  exact (Set.Ioi_infinite (0 : ℝ)).mono (fun x hx => h x hx)

end KLL
