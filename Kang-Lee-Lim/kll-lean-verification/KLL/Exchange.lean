import KLL.Ptolemy

/-!
# Ordinary and normalized Ptolemy exchange

This file proves the scalar normalization identities; it does not assume
an external laminated-lambda-length identification.
-/
namespace KLL
open Polynomial

/-- The number of crossings of an edge with a single straight chord. -/
def colorDist (a b : Bool) : ℕ := if a = b then 0 else 1

/-- Ordinary lambda-length factor for an edge crossing the lamination. -/
def edgeWeight (z : ℝ) (a b : Bool) : ℝ := z ^ colorDist a b

/-- Distance factor from an anchor on side zero. -/
def anchorWeight (z : ℝ) (a : Bool) : ℝ := if a then z else 1

/-- The sole impossible pattern for three cyclic vertices after a side-zero anchor. -/
def TriangleColors (a b c : Bool) : Prop := ¬ (a = true ∧ b = true ∧ c = false)

lemma cut_triangleColors {lo hi u w v : ℕ} (huw : u ≤ w) (hwv : w ≤ v) :
    TriangleColors (cutColor lo hi u) (cutColor lo hi v) (cutColor lo hi w) := by
  intro h
  have hc := cutColor_convex huw hwv h.1 h.2.1
  rw [h.2.2] at hc
  contradiction

lemma edgeWeight_ne_zero {z : ℝ} (hz : z ≠ 0) (a b : Bool) : edgeWeight z a b ≠ 0 :=
  pow_ne_zero _ hz

/-- The U/V/addition rule is exactly ordinary Ptolemy after normalization. -/
theorem normalizedNew_ptolemy (cu cv cw : Bool) (hc : TriangleColors cu cv cw)
    (f g : ℝ[X]) (q z : ℝ) (hq : q * z ^ 2 = 1) :
    edgeWeight z cu cv *
        (anchorWeight z cw * (normalizedNew cu cv cw f g).eval q) =
      (anchorWeight z cu * f.eval q) * edgeWeight z cv cw +
        (anchorWeight z cv * g.eval q) * edgeWeight z cu cw := by
  have hf := congrArg (fun x : ℝ => x * f.eval q) hq
  have hg := congrArg (fun x : ℝ => x * g.eval q) hq
  cases cu <;> cases cv <;> cases cw <;>
    simp [TriangleColors, edgeWeight, colorDist, anchorWeight, normalizedNew] at hc ⊢ <;>
    nlinarith [hf, hg]

/-- The first monomial receives q in the cyclic 0011 pattern. -/
def quadFirst (a b c d : Bool) : Bool := decide (a = b ∧ c = d ∧ a ≠ c)

/-- The second monomial receives q in the cyclic 0110 pattern. -/
def quadSecond (a b c d : Bool) : Bool := decide (a = d ∧ b = c ∧ a ≠ b)

/-- Four cyclic vertices cannot alternate sides of a straight chord. -/
def QuadrilateralColors (a b c d : Bool) : Prop :=
  ¬ (a = c ∧ b = d ∧ a ≠ b)

/-- Signed single-lamination shear: +1 for one crossing shape, -1 for the other. -/
def quadShear (a b c d : Bool) : ℤ :=
  (if quadFirst a b c d then 1 else 0) - (if quadSecond a b c d then 1 else 0)

lemma quad_not_both (a b c d : Bool) :
    ¬ (quadFirst a b c d = true ∧ quadSecond a b c d = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Normalization produces the positive/negative parts of exactly one frozen row. -/
theorem quad_normalization (a b c d : Bool) (hc : QuadrilateralColors a b c d)
    (q z A B : ℝ) (hq : q * z ^ 2 = 1) :
    (edgeWeight z a c * edgeWeight z b d) *
        (q ^ (quadShear a b c d).toNat * A +
          q ^ (-quadShear a b c d).toNat * B) =
      (edgeWeight z a b * edgeWeight z c d) * A +
        (edgeWeight z b c * edgeWeight z d a) * B := by
  have hA := congrArg (fun x : ℝ => x * A) hq
  have hB := congrArg (fun x : ℝ => x * B) hq
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [QuadrilateralColors, edgeWeight, colorDist, quadShear, quadFirst,
      quadSecond] at hc ⊢ <;> nlinarith [hA, hB]

/-- The normalized relation is the one-frozen-variable cluster exchange relation. -/
theorem normalized_quad_exchange (a b c d : Bool)
    (hc : QuadrilateralColors a b c d) (q z A B C D E F : ℝ)
    (hq : q * z ^ 2 = 1)
    (hP : (edgeWeight z a c * E) * (edgeWeight z b d * F) =
      (edgeWeight z a b * A) * (edgeWeight z c d * C) +
        (edgeWeight z b c * B) * (edgeWeight z d a * D)) :
    E * F = q ^ (quadShear a b c d).toNat * (A * C) +
      q ^ (-quadShear a b c d).toNat * (B * D) := by
  have hz : z ≠ 0 := by intro hz; simp [hz] at hq
  have hw : edgeWeight z a c * edgeWeight z b d ≠ 0 :=
    mul_ne_zero (edgeWeight_ne_zero hz _ _) (edgeWeight_ne_zero hz _ _)
  apply mul_left_cancel₀ hw
  calc
    (edgeWeight z a c * edgeWeight z b d) * (E * F) =
        (edgeWeight z a c * E) * (edgeWeight z b d * F) := by ring
    _ = (edgeWeight z a b * A) * (edgeWeight z c d * C) +
        (edgeWeight z b c * B) * (edgeWeight z d a * D) := hP
    _ = (edgeWeight z a b * edgeWeight z c d) * (A * C) +
        (edgeWeight z b c * edgeWeight z d a) * (B * D) := by ring
    _ = _ := (quad_normalization a b c d hc q z (A * C) (B * D) hq).symm

lemma normalizedNew_division (cu cv cw : Bool) (hc : TriangleColors cu cv cw)
    (f g : ℝ[X]) (q z : ℝ) (hq : q * z ^ 2 = 1) :
    ((anchorWeight z cu * f.eval q) * edgeWeight z cv cw +
        (anchorWeight z cv * g.eval q) * edgeWeight z cu cw) /
        edgeWeight z cu cv =
      anchorWeight z cw * (normalizedNew cu cv cw f g).eval q := by
  have hz : z ≠ 0 := by intro hz; simp [hz] at hq
  apply (div_eq_iff (edgeWeight_ne_zero hz cu cv)).mpr
  convert (normalizedNew_ptolemy cu cv cw hc f g q z hq).symm using 1 <;> ring

namespace CrossingStrip

/-- Ordinary, unnormalized Ptolemy propagation along an actual crossing strip. -/
noncomputable def ordinaryPtolemy {b u v : ℕ} (s : CrossingStrip b u v)
    (lo hi : ℕ) (z F G : ℝ) : ℝ :=
  match s with
  | .last _ _ =>
      (F * edgeWeight z (cutColor lo hi v) (cutColor lo hi b) +
        G * edgeWeight z (cutColor lo hi u) (cutColor lo hi b)) /
        edgeWeight z (cutColor lo hi u) (cutColor lo hi v)
  | @CrossingStrip.left _ _ _ w _ _ _ tail =>
      tail.ordinaryPtolemy lo hi z F
        ((F * edgeWeight z (cutColor lo hi v) (cutColor lo hi w) +
          G * edgeWeight z (cutColor lo hi u) (cutColor lo hi w)) /
          edgeWeight z (cutColor lo hi u) (cutColor lo hi v))
  | @CrossingStrip.right _ _ _ w _ _ _ tail =>
      tail.ordinaryPtolemy lo hi z
        ((F * edgeWeight z (cutColor lo hi v) (cutColor lo hi w) +
          G * edgeWeight z (cutColor lo hi u) (cutColor lo hi w)) /
          edgeWeight z (cutColor lo hi u) (cutColor lo hi v)) G

/-- The polynomial recurrence agrees exactly with ordinary scalar Ptolemy. -/
theorem ordinary_eq_normalized {b u v lo hi : ℕ} (s : CrossingStrip b u v)
    (q z : ℝ) (hq : q * z ^ 2 = 1) (f g : ℝ[X]) :
    s.ordinaryPtolemy lo hi z
        (anchorWeight z (cutColor lo hi u) * f.eval q)
        (anchorWeight z (cutColor lo hi v) * g.eval q) =
      anchorWeight z (cutColor lo hi b) * (s.ptolemy lo hi f g).eval q := by
  induction s generalizing f g with
  | @last u v hub hbv =>
      exact normalizedNew_division _ _ _ (cut_triangleColors hub.le hbv.le) f g q z hq
  | @left u v w hub hbw hwv tail ih =>
      change tail.ordinaryPtolemy lo hi z _ _ = _
      rw [normalizedNew_division _ _ _
        (cut_triangleColors (by omega : u ≤ w) hwv.le) f g q z hq]
      exact ih f (normalizedNew (cutColor lo hi u) (cutColor lo hi v)
        (cutColor lo hi w) f g)
  | @right u v w huw hwb hbv tail ih =>
      change tail.ordinaryPtolemy lo hi z _ _ = _
      rw [normalizedNew_division _ _ _
        (cut_triangleColors huw.le (by omega : w ≤ v)) f g q z hq]
      exact ih (normalizedNew (cutColor lo hi u) (cutColor lo hi v)
        (cutColor lo hi w) f g) g

end CrossingStrip

end KLL
