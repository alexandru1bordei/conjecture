import KLL.Ptolemy

namespace KLL
open Polynomial

/-- A real polynomial is the exact image of a polynomial with natural coefficients. -/
def NaturalCoeffs (p : ℝ[X]) : Prop :=
  ∃ r : ℕ[X], r.map (Nat.castRingHom ℝ) = p

lemma NaturalCoeffs.one : NaturalCoeffs (1 : ℝ[X]) := by
  exact ⟨1, by simp⟩

lemma NaturalCoeffs.add {f g : ℝ[X]} (hf : NaturalCoeffs f) (hg : NaturalCoeffs g) :
    NaturalCoeffs (f + g) := by
  rcases hf with ⟨fN, rfl⟩
  rcases hg with ⟨gN, rfl⟩
  exact ⟨fN + gN, by simp⟩

lemma NaturalCoeffs.X_mul {f : ℝ[X]} (hf : NaturalCoeffs f) :
    NaturalCoeffs (X * f) := by
  rcases hf with ⟨fN, rfl⟩
  exact ⟨X * fN, by simp⟩

lemma NaturalCoeffs.coeff {p : ℝ[X]} (hp : NaturalCoeffs p) (n : ℕ) :
    ∃ m : ℕ, p.coeff n = (m : ℝ) := by
  rcases hp with ⟨r, rfl⟩
  exact ⟨r.coeff n, by simp⟩

lemma normalizedNew_naturalCoeffs (cu cv cw : Bool) {f g : ℝ[X]}
    (hf : NaturalCoeffs f) (hg : NaturalCoeffs g) :
    NaturalCoeffs (normalizedNew cu cv cw f g) := by
  unfold normalizedNew
  split_ifs
  · exact hf.X_mul.add hg
  · exact hf.add hg.X_mul
  · exact hf.add hg

namespace CrossingStrip

lemma ptolemy_naturalCoeffs {b u v : ℕ} (s : CrossingStrip b u v)
    (lo hi : ℕ) {f g : ℝ[X]} (hf : NaturalCoeffs f) (hg : NaturalCoeffs g) :
    NaturalCoeffs (s.ptolemy lo hi f g) := by
  induction s generalizing f g with
  | last hub hbv => exact normalizedNew_naturalCoeffs _ _ _ hf hg
  | left hub hbw hwv tail ih =>
      exact ih hf (normalizedNew_naturalCoeffs _ _ _ hf hg)
  | right huw hwb hbv tail ih =>
      exact ih (normalizedNew_naturalCoeffs _ _ _ hf hg) hg

end CrossingStrip

namespace ArcTrace

theorem cPolynomial_naturalCoeffs {a b : ℕ} (tr : ArcTrace a b) (lo hi : ℕ) :
    NaturalCoeffs (tr.cPolynomial lo hi) := by
  cases tr with
  | initial => exact NaturalCoeffs.one
  | crossed u v hau hub hbv strip =>
      exact strip.ptolemy_naturalCoeffs lo hi
        (by simpa using NaturalCoeffs.one) (by simpa using NaturalCoeffs.one)

end ArcTrace

namespace Triangulation

theorem cPolynomial_naturalCoeffs {n : ℕ} (T : Triangulation 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) :
    NaturalCoeffs (T.cPolynomial lo hi b hb0 hbn) :=
  (T.arcTrace b hb0 hbn).cPolynomial_naturalCoeffs lo hi

theorem cPolynomial_coeff_nat {n : ℕ} (T : Triangulation 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) (k : ℕ) :
    ∃ m : ℕ, (T.cPolynomial lo hi b hb0 hbn).coeff k = (m : ℝ) :=
  (T.cPolynomial_naturalCoeffs lo hi b hb0 hbn).coeff k

end Triangulation
end KLL
