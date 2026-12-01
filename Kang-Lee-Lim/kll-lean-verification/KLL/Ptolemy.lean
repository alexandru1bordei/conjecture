import KLL.Geometry
import KLL.RealRoots

namespace KLL
open Polynomial

/-- Normalized Ptolemy expression from a fixed starting vertex of color zero. -/
noncomputable def normalizedNew (cu cv cw : Bool) (f g : ℝ[X]) : ℝ[X] :=
  if cu = false ∧ cv = true ∧ cw = true then X * f + g
  else if cu = true ∧ cv = false ∧ cw = true then f + X * g
  else f + g

namespace CrossingStrip

/-- Propagation through actual successive triangles, after the incoming edge
has been crossed. The two inputs are normalized distances from the fixed anchor. -/
noncomputable def ptolemy {b u v : ℕ} (s : CrossingStrip b u v)
    (lo hi : ℕ) (f g : ℝ[X]) : ℝ[X] :=
  match s with
  | .last _ _ => normalizedNew (cutColor lo hi u) (cutColor lo hi v)
      (cutColor lo hi b) f g
  | @CrossingStrip.left _ _ _ w _ _ _ tail =>
      tail.ptolemy lo hi f
        (normalizedNew (cutColor lo hi u) (cutColor lo hi v) (cutColor lo hi w) f g)
  | @CrossingStrip.right _ _ _ w _ _ _ tail =>
      tail.ptolemy lo hi
        (normalizedNew (cutColor lo hi u) (cutColor lo hi v) (cutColor lo hi w) f g) g

/-- Coefficients of ordinary addition propagation in a monochromatic strip. -/
def monoWeights {b u v : ℕ} (s : CrossingStrip b u v) : ℝ × ℝ :=
  match s with
  | .last _ _ => (1, 1)
  | .left _ _ _ tail =>
      (tail.monoWeights.1 + tail.monoWeights.2, tail.monoWeights.2)
  | .right _ _ _ tail =>
      (tail.monoWeights.1, tail.monoWeights.1 + tail.monoWeights.2)

lemma monoWeights_pos {b u v : ℕ} (s : CrossingStrip b u v) :
    0 < s.monoWeights.1 ∧ 0 < s.monoWeights.2 := by
  induction s with
  | last hub hbv => norm_num [monoWeights]
  | left hub hbw hwv tail ih => exact ⟨add_pos ih.1 ih.2, ih.2⟩
  | right huw hwb hbv tail ih => exact ⟨ih.1, add_pos ih.1 ih.2⟩

lemma ptolemy_mono {b u v lo hi : ℕ} (s : CrossingStrip b u v)
    (c : Bool) (hcolor : ∀ x, u ≤ x → x ≤ v → cutColor lo hi x = c)
    (f g : ℝ[X]) :
    s.ptolemy lo hi f g = C s.monoWeights.1 * f + C s.monoWeights.2 * g := by
  induction s generalizing f g with
  | @last u v hub hbv =>
      have hu := hcolor u (by omega) (by omega)
      have hv := hcolor v (by omega) (by omega)
      have hb := hcolor b (by omega) (by omega)
      cases c <;> simp [ptolemy, monoWeights, normalizedNew, hu, hv, hb]
  | @left u v w hub hbw hwv tail ih =>
      have hu := hcolor u (by omega) (by omega)
      have hv := hcolor v (by omega) (by omega)
      have hw := hcolor w (by omega) (by omega)
      have hn : normalizedNew (cutColor lo hi u) (cutColor lo hi v)
          (cutColor lo hi w) f g = f + g := by
        cases c <;> simp [normalizedNew, hu, hv, hw]
      have ht : ∀ x, u ≤ x → x ≤ w → cutColor lo hi x = c := by
        intro x hux hxw
        exact hcolor x hux (by omega)
      change tail.ptolemy lo hi f _ = _
      rw [hn, ih ht f (f + g)]
      simp only [monoWeights, C_add]
      ring
  | @right u v w huw hwb hbv tail ih =>
      have hu := hcolor u (by omega) (by omega)
      have hv := hcolor v (by omega) (by omega)
      have hw := hcolor w (by omega) (by omega)
      have hn : normalizedNew (cutColor lo hi u) (cutColor lo hi v)
          (cutColor lo hi w) f g = f + g := by
        cases c <;> simp [normalizedNew, hu, hv, hw]
      have ht : ∀ x, w ≤ x → x ≤ v → cutColor lo hi x = c := by
        intro x hwx hxv
        exact hcolor x (by omega) hxv
      change tail.ptolemy lo hi _ g = _
      rw [hn, ih ht (f + g) g]
      simp only [monoWeights, C_add]
      ring

end CrossingStrip

/-- A conclusion derived from interval geometry and actual Ptolemy propagation,
not an assumption about a polygon or its coefficients. -/
def HasUVOutput (p : ℝ[X]) : Prop :=
  ∃ f g : ℝ[X], UVPair f g ∧
    ((∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ p = C a * f + C b * g) ∨
     (∃ a b : ℝ, 0 ≤ a ∧ 0 < b ∧ p = C a * X * f + C b * g))

lemma HasUVOutput.of_left {f g : ℝ[X]} (h : UVPair f g)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    HasUVOutput (C a * f + C b * g) :=
  ⟨f, g, h, Or.inl ⟨a, b, ha, hb, rfl⟩⟩

lemma HasUVOutput.of_right {f g : ℝ[X]} (h : UVPair f g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    HasUVOutput (C a * X * f + C b * g) :=
  ⟨f, g, h, Or.inr ⟨a, b, ha, hb, rfl⟩⟩

lemma HasUVOutput.constant {a : ℝ} (ha : 0 < a) : HasUVOutput (C a) := by
  have h := HasUVOutput.of_left (UVPair.initial a 1 ha (by norm_num))
    (a := 1) (b := 0) (by norm_num) (by norm_num)
  simpa using h

end KLL

namespace KLL
open Polynomial
namespace CrossingStrip

lemma ptolemy_mixed01 {b u v lo hi : ℕ} (s : CrossingStrip b u v)
    (hu : cutColor lo hi u = false) (hv : cutColor lo hi v = true)
    {f g : ℝ[X]} (hfg : UVPair f g) : HasUVOutput (s.ptolemy lo hi f g) := by
  induction s generalizing f g with
  | @last u v hub hbv =>
      cases hb : cutColor lo hi b
      · simpa [ptolemy, normalizedNew, hu, hv, hb] using
          (HasUVOutput.of_left hfg (a := 1) (b := 1) (by norm_num) (by norm_num))
      · simpa [ptolemy, normalizedNew, hu, hv, hb] using
          (HasUVOutput.of_right hfg (a := 1) (b := 1) (by norm_num) (by norm_num))
  | @left u v w hub hbw hwv tail ih =>
      cases hw : cutColor lo hi w
      · have hwlt : w < lo := by
          have hvi := (cutColor_eq_true lo hi v).mp hv
          have hwi := (cutColor_eq_false lo hi w).mp hw
          omega
        have ht : ∀ x, u ≤ x → x ≤ w → cutColor lo hi x = false := by
          intro x hux hxw
          rw [cutColor_eq_false]
          omega
        have he := tail.ptolemy_mono false ht f (f + g)
        have hp := tail.monoWeights_pos
        change HasUVOutput (tail.ptolemy lo hi f _)
        simp only [normalizedNew, hu, hv, hw, Bool.false_eq_true, and_false,
          and_true, and_self, ↓reduceIte]
        rw [he]
        convert (HasUVOutput.of_left hfg
          (a := tail.monoWeights.1 + tail.monoWeights.2)
          (b := tail.monoWeights.2) (add_pos hp.1 hp.2) (le_of_lt hp.2)) using 1
        simp only [C_add]
        ring
      · change HasUVOutput (tail.ptolemy lo hi f _)
        simp only [normalizedNew, hu, hv, hw, and_self, ↓reduceIte]
        exact ih hu hw (UVPair.lower hfg)
  | @right u v w huw hwb hbv tail ih =>
      cases hw : cutColor lo hi w
      · change HasUVOutput (tail.ptolemy lo hi _ g)
        simp only [normalizedNew, hu, hv, hw, Bool.false_eq_true, and_false,
          and_true, and_self, ↓reduceIte]
        exact ih hw hv (UVPair.upper hfg)
      · have ht : ∀ x, w ≤ x → x ≤ v → cutColor lo hi x = true := by
          intro x hwx hxv
          exact cutColor_convex hwx hxv hw hv
        have he := tail.ptolemy_mono true ht (X * f + g) g
        have hp := tail.monoWeights_pos
        change HasUVOutput (tail.ptolemy lo hi _ g)
        simp only [normalizedNew, hu, hv, hw, and_self, ↓reduceIte]
        rw [he]
        convert (HasUVOutput.of_right hfg
          (a := tail.monoWeights.1)
          (b := tail.monoWeights.1 + tail.monoWeights.2)
          (le_of_lt hp.1) (add_pos hp.1 hp.2)) using 1
        simp only [C_add]
        ring

lemma ptolemy_mixed10 {b u v lo hi : ℕ} (s : CrossingStrip b u v)
    (hu : cutColor lo hi u = true) (hv : cutColor lo hi v = false)
    {f g : ℝ[X]} (hgf : UVPair g f) : HasUVOutput (s.ptolemy lo hi f g) := by
  induction s generalizing f g with
  | @last u v hub hbv =>
      cases hb : cutColor lo hi b
      · convert (HasUVOutput.of_left hgf (a := 1) (b := 1) (by norm_num) (by norm_num)) using 1 <;>
          simp [ptolemy, normalizedNew, hu, hv, hb, add_comm]
      · convert (HasUVOutput.of_right hgf (a := 1) (b := 1) (by norm_num) (by norm_num)) using 1 <;>
          simp [ptolemy, normalizedNew, hu, hv, hb, add_comm]
  | @left u v w hub hbw hwv tail ih =>
      cases hw : cutColor lo hi w
      · change HasUVOutput (tail.ptolemy lo hi f _)
        simp only [normalizedNew, hu, hv, hw, Bool.true_eq_false, Bool.false_eq_true,
          and_false, and_true, false_and, ↓reduceIte]
        have hnew : UVPair (f + g) f := by simpa [add_comm] using UVPair.upper hgf
        exact ih hu hw hnew
      · have ht : ∀ x, u ≤ x → x ≤ w → cutColor lo hi x = true := by
          intro x hux hxw
          exact cutColor_convex hux hxw hu hw
        have he := tail.ptolemy_mono true ht f (f + X * g)
        have hp := tail.monoWeights_pos
        change HasUVOutput (tail.ptolemy lo hi f _)
        simp only [normalizedNew, hu, hv, hw, Bool.true_eq_false, false_and,
          and_self, ↓reduceIte]
        rw [he]
        convert (HasUVOutput.of_right hgf
          (a := tail.monoWeights.2)
          (b := tail.monoWeights.1 + tail.monoWeights.2)
          (le_of_lt hp.2) (add_pos hp.1 hp.2)) using 1
        simp only [C_add]
        ring
  | @right u v w huw hwb hbv tail ih =>
      cases hw : cutColor lo hi w
      · have hwgt : hi < w := by
          have hui := (cutColor_eq_true lo hi u).mp hu
          have hwi := (cutColor_eq_false lo hi w).mp hw
          omega
        have ht : ∀ x, w ≤ x → x ≤ v → cutColor lo hi x = false := by
          intro x hwx hxv
          rw [cutColor_eq_false]
          omega
        have he := tail.ptolemy_mono false ht (f + g) g
        have hp := tail.monoWeights_pos
        change HasUVOutput (tail.ptolemy lo hi _ g)
        simp only [normalizedNew, hu, hv, hw, Bool.true_eq_false, Bool.false_eq_true,
          and_false, and_true, false_and, ↓reduceIte]
        rw [he]
        convert (HasUVOutput.of_left hgf
          (a := tail.monoWeights.1 + tail.monoWeights.2)
          (b := tail.monoWeights.1) (add_pos hp.1 hp.2) (le_of_lt hp.1)) using 1
        simp only [C_add]
        ring
      · change HasUVOutput (tail.ptolemy lo hi _ g)
        simp only [normalizedNew, hu, hv, hw, Bool.true_eq_false, false_and,
          and_self, ↓reduceIte]
        have hnew : UVPair g (f + X * g) := by simpa [add_comm] using UVPair.lower hgf
        exact ih hw hv hnew

/-- All nested polygon strips, for every interval cut and all positive
constant initial endpoint values, have the required endpoint form. -/
theorem ptolemy_hasUVOutput {b u v lo hi : ℕ} (s : CrossingStrip b u v)
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    HasUVOutput (s.ptolemy lo hi (C a) (C c)) := by
  induction s generalizing a c with
  | @last u v hub hbv =>
      cases hu : cutColor lo hi u <;> cases hv : cutColor lo hi v
      · have he : normalizedNew false false (cutColor lo hi b) (C a) (C c) = C (a + c) := by
          simp [normalizedNew, C_add]
        simpa [ptolemy, hu, hv, he] using HasUVOutput.constant (add_pos ha hc)
      · exact ptolemy_mixed01 (.last hub hbv) hu hv (UVPair.initial a c ha hc)
      · exact ptolemy_mixed10 (.last hub hbv) hu hv (UVPair.initial c a hc ha)
      · have hb : cutColor lo hi b = true := cutColor_convex (by omega) (by omega) hu hv
        simpa [ptolemy, normalizedNew, hu, hv, hb, C_add] using
          HasUVOutput.constant (add_pos ha hc)
  | @left u v w hub hbw hwv tail ih =>
      cases hu : cutColor lo hi u <;> cases hv : cutColor lo hi v
      · change HasUVOutput (tail.ptolemy lo hi (C a) _)
        simp only [normalizedNew, hu, hv, Bool.false_eq_true, and_false,
          false_and, ↓reduceIte]
        rw [← C_add]
        exact ih a (a + c) ha (add_pos ha hc)
      · exact ptolemy_mixed01 (.left hub hbw hwv tail) hu hv (UVPair.initial a c ha hc)
      · exact ptolemy_mixed10 (.left hub hbw hwv tail) hu hv (UVPair.initial c a hc ha)
      · have ht : ∀ x, u ≤ x → x ≤ v → cutColor lo hi x = true := by
          intro x hux hxv
          exact cutColor_convex hux hxv hu hv
        rw [ptolemy_mono (.left hub hbw hwv tail) true ht]
        simp only [← C_mul, ← C_add]
        apply HasUVOutput.constant
        have hp := (CrossingStrip.left hub hbw hwv tail).monoWeights_pos
        exact add_pos (mul_pos hp.1 ha) (mul_pos hp.2 hc)
  | @right u v w huw hwb hbv tail ih =>
      cases hu : cutColor lo hi u <;> cases hv : cutColor lo hi v
      · change HasUVOutput (tail.ptolemy lo hi _ (C c))
        simp only [normalizedNew, hu, hv, Bool.false_eq_true, and_false,
          false_and, ↓reduceIte]
        rw [← C_add]
        exact ih (a + c) c (add_pos ha hc) hc
      · exact ptolemy_mixed01 (.right huw hwb hbv tail) hu hv (UVPair.initial a c ha hc)
      · exact ptolemy_mixed10 (.right huw hwb hbv tail) hu hv (UVPair.initial c a hc ha)
      · have ht : ∀ x, u ≤ x → x ≤ v → cutColor lo hi x = true := by
          intro x hux hxv
          exact cutColor_convex hux hxv hu hv
        rw [ptolemy_mono (.right huw hwb hbv tail) true ht]
        simp only [← C_mul, ← C_add]
        apply HasUVOutput.constant
        have hp := (CrossingStrip.right huw hwb hbv tail).monoWeights_pos
        exact add_pos (mul_pos hp.1 ha) (mul_pos hp.2 hc)

end CrossingStrip
end KLL

namespace KLL
open Polynomial

/-- Consequences of the derived endpoint certificate. -/
theorem HasUVOutput.properties {p : ℝ[X]} (h : HasUVOutput p) :
    RealRooted p ∧ NonnegCoeffs p ∧ 0 < p.coeff 0 := by
  rcases h with ⟨f, g, hfg, hout⟩
  rcases hout with ⟨a, b, ha, hb, rfl⟩ | ⟨a, b, ha, hb, rfl⟩
  · exact ⟨hfg.left_output_realRooted ha hb,
      hfg.left_output_nonnegCoeffs ha hb, hfg.left_output_constant_pos ha hb⟩
  · exact ⟨hfg.right_output_realRooted ha hb,
      hfg.right_output_nonnegCoeffs ha hb, hfg.right_output_constant_pos ha hb⟩

namespace ArcTrace

/-- The normalized Ptolemy polynomial of the actual chord trace. Initial
endpoint values are `1` because its two starting sides belong to the
initial triangulation (see `Triangulation.arcTrace_startEdges_subset`). -/
noncomputable def cPolynomial {a b : ℕ} (tr : ArcTrace a b) (lo hi : ℕ) : ℝ[X] :=
  match tr with
  | .initial => 1
  | .crossed _ _ _ _ _ strip => strip.ptolemy lo hi (C 1) (C 1)

theorem cPolynomial_hasUVOutput {a b : ℕ} (tr : ArcTrace a b) (lo hi : ℕ) :
    HasUVOutput (tr.cPolynomial lo hi) := by
  cases tr with
  | initial => simpa [cPolynomial] using HasUVOutput.constant (a := 1) (by norm_num)
  | crossed u v hau hub hbv strip =>
      exact strip.ptolemy_hasUVOutput 1 1 (by norm_num) (by norm_num)

end ArcTrace

namespace Triangulation

/-- The single-lamination coefficient polynomial for a chord anchored at
vertex `0` in an arbitrary recursively triangulated marked polygon.
The cut's one-colored vertices form the interval `[lo,hi]`; for a genuine
single curve not passing through the anchor, `0<lo` and `hi≤n`.
No recurrence word, root condition, or log-concavity is assumed. -/
noncomputable def cPolynomial {n : ℕ} (T : Triangulation 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) : ℝ[X] :=
  (T.arcTrace b hb0 hbn).cPolynomial lo hi

theorem cPolynomial_hasUVOutput {n : ℕ} (T : Triangulation 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) :
    HasUVOutput (T.cPolynomial lo hi b hb0 hbn) :=
  (T.arcTrace b hb0 hbn).cPolynomial_hasUVOutput lo hi

/-- Real-rootedness, coefficient nonnegativity and positive constant term
for every polygon, triangulation, interval cut, and target chord. -/
theorem cPolynomial_properties {n : ℕ} (T : Triangulation 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) :
    RealRooted (T.cPolynomial lo hi b hb0 hbn) ∧
    NonnegCoeffs (T.cPolynomial lo hi b hb0 hbn) ∧
    0 < (T.cPolynomial lo hi b hb0 hbn).coeff 0 :=
  (T.cPolynomial_hasUVOutput lo hi b hb0 hbn).properties

end Triangulation
end KLL
