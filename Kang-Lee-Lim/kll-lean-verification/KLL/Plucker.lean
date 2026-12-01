import KLL.Exchange
import Mathlib

namespace KLL

/-- An ordinary two-dimensional Plücker coordinate. -/
def det2 (a b : ℝ × ℝ) : ℝ := a.1*b.2-a.2*b.1

theorem det2_ptolemy (a b c d : ℝ × ℝ) :
    det2 a c * det2 b d = det2 a b * det2 c d + det2 b c * det2 a d := by
  simp only [det2]
  ring

private noncomputable def interpolate (a b : ℝ × ℝ) (x y z : ℝ) : ℝ × ℝ :=
  (y/z*a.1+x/z*b.1, y/z*a.2+x/z*b.2)

private lemma det2_interpolate_left (a b : ℝ × ℝ) (x y z : ℝ)
    (hz : z ≠ 0) (hab : det2 a b = z) :
    det2 a (interpolate a b x y z) = x := by
  simp only [interpolate, det2] at *
  field_simp
  linear_combination x * hab

private lemma det2_interpolate_right (a b : ℝ × ℝ) (x y z : ℝ)
    (hz : z ≠ 0) (hab : det2 a b = z) :
    det2 (interpolate a b x y z) b = y := by
  simp only [interpolate, det2] at *
  field_simp
  linear_combination y * hab

/-- Every recursive polygon triangulation, with arbitrary nonzero initial
edge lengths, has a global Plücker realization. Its Ptolemy identities
are consequences of the determinant identity, not assumed hypotheses. -/
theorem Triangulation.exists_plucker {a b : ℕ} (T : Triangulation a b)
    (weight : ℕ → ℕ → ℝ) (hw : ∀ i j, i < j → weight i j ≠ 0)
    (A B : ℝ × ℝ) (hAB : det2 A B = weight a b) :
    ∃ v : ℕ → ℝ × ℝ, v a = A ∧ v b = B ∧
      ∀ i j, (i,j) ∈ T.edges → det2 (v i) (v j) = weight i j := by
  induction T generalizing A B with
  | edge a =>
    refine ⟨fun x => if x = a then A else B, by simp, by simp, ?_⟩
    intro i j hij
    have he : i = a ∧ j = a+1 := by simpa [Triangulation.edges] using hij
    rcases he with ⟨rfl,rfl⟩
    simpa using hAB
  | @split a b w haw hwb left right ihl ihr =>
    let W := interpolate A B (weight a w) (weight w b) (weight a b)
    have haw' : det2 A W = weight a w :=
      det2_interpolate_left A B _ _ _ (hw a b (by omega)) hAB
    have hwb' : det2 W B = weight w b :=
      det2_interpolate_right A B _ _ _ (hw a b (by omega)) hAB
    obtain ⟨vl, hvla, hvlw, hvl⟩ := ihl A W haw'
    obtain ⟨vr, hvrw, hvrb, hvr⟩ := ihr W B hwb'
    let v : ℕ → ℝ × ℝ := fun x => if x ≤ w then vl x else vr x
    have hvleft (x : ℕ) (hx : x ≤ w) : v x = vl x := by simp [v,hx]
    have hvright (x : ℕ) (hx : w ≤ x) : v x = vr x := by
      by_cases h : x ≤ w
      · have he : x = w := by omega
        simp [v, he, hvlw, hvrw]
      · simp [v,h]
    refine ⟨v, (hvleft a (by omega)).trans hvla,
      (hvright b (by omega)).trans hvrb, ?_⟩
    intro i j hij
    simp only [Triangulation.edges, Finset.mem_insert, Finset.mem_union] at hij
    rcases hij with he | hl | hr
    · have hia : i = a := congrArg Prod.fst he
      have hjb : j = b := congrArg Prod.snd he
      subst i; subst j
      rw [hvleft a (by omega), hvright b (by omega), hvla, hvrb]
      exact hAB
    · have hbounds := left.mem_edges_bounds hl
      rw [hvleft i (by omega), hvleft j (by omega)]
      exact hvl i j hl
    · have hbounds := right.mem_edges_bounds hr
      rw [hvright i (by omega), hvright j (by omega)]
      exact hvr i j hr

lemma edgeWeight_comm (z : ℝ) (a b : Bool) :
    edgeWeight z a b = edgeWeight z b a := by
  simp only [edgeWeight, colorDist, eq_comm]

/-- Global edge realization from independent initial lambda coordinates. -/
theorem Triangulation.exists_edge_realization {a b : ℕ} (T : Triangulation a b)
    (lo hi : ℕ) (z : ℝ) (hz : z ≠ 0) :
    ∃ V : ℕ → ℝ × ℝ, ∀ i j, (i,j) ∈ T.edges →
      det2 (V i) (V j) = edgeWeight z (cutColor lo hi i) (cutColor lo hi j) := by
  let weight := fun i j => edgeWeight z (cutColor lo hi i) (cutColor lo hi j)
  obtain ⟨V, hA, hB, hV⟩ := T.exists_plucker weight
    (fun i j _ => edgeWeight_ne_zero hz _ _) (1,0) (0,weight a b) (by simp [det2])
  exact ⟨V, hV⟩

private lemma det2_step (V : ℕ → ℝ × ℝ) (a u w v lo hi : ℕ)
    (z : ℝ) (hz : z ≠ 0)
    (huw : det2 (V u) (V w) = edgeWeight z (cutColor lo hi u) (cutColor lo hi w))
    (hwv : det2 (V w) (V v) = edgeWeight z (cutColor lo hi w) (cutColor lo hi v))
    (huv : det2 (V u) (V v) = edgeWeight z (cutColor lo hi u) (cutColor lo hi v)) :
    (det2 (V a) (V u) * edgeWeight z (cutColor lo hi v) (cutColor lo hi w) +
      det2 (V a) (V v) * edgeWeight z (cutColor lo hi u) (cutColor lo hi w)) /
      edgeWeight z (cutColor lo hi u) (cutColor lo hi v) = det2 (V a) (V w) := by
  apply (div_eq_iff (edgeWeight_ne_zero hz _ _)).mpr
  have hP := det2_ptolemy (V a) (V u) (V w) (V v)
  rw [huw, hwv, huv] at hP
  simpa [edgeWeight_comm, mul_comm, mul_left_comm, mul_assoc] using hP.symm

/-- The computed strip expansion agrees with a coherent global lambda
realization. Global Ptolemy coherence is furnished by actual determinants. -/
theorem CrossingStrip.ordinary_eq_det {b u v lo hi : ℕ} (s : CrossingStrip b u v)
    (V : ℕ → ℝ × ℝ) (a : ℕ) (z : ℝ) (hz : z ≠ 0)
    (hT : ∀ i j k, (i,j,k) ∈ s.triangles →
      det2 (V i) (V j) = edgeWeight z (cutColor lo hi i) (cutColor lo hi j) ∧
      det2 (V j) (V k) = edgeWeight z (cutColor lo hi j) (cutColor lo hi k) ∧
      det2 (V i) (V k) = edgeWeight z (cutColor lo hi i) (cutColor lo hi k)) :
    s.ordinaryPtolemy lo hi z (det2 (V a) (V u)) (det2 (V a) (V v)) =
      det2 (V a) (V b) := by
  induction s with
  | @last u v hub hbv =>
    obtain ⟨h1,h2,h3⟩ := hT u b v (by simp [CrossingStrip.triangles])
    exact det2_step V a u b v lo hi z hz h1 h2 h3
  | @left u v w hub hbw hwv tail ih =>
    obtain ⟨h1,h2,h3⟩ := hT u w v (by simp [CrossingStrip.triangles])
    simp only [CrossingStrip.ordinaryPtolemy]
    rw [det2_step V a u w v lo hi z hz h1 h2 h3]
    exact ih (fun i j k h => hT i j k (by simp [CrossingStrip.triangles,h]))
  | @right u v w huw hwb hbv tail ih =>
    obtain ⟨h1,h2,h3⟩ := hT u w v (by simp [CrossingStrip.triangles])
    simp only [CrossingStrip.ordinaryPtolemy]
    rw [det2_step V a u w v lo hi z hz h1 h2 h3]
    exact ih (fun i j k h => hT i j k (by simp [CrossingStrip.triangles,h]))

lemma edgeWeight_false (z : ℝ) (a : Bool) :
    edgeWeight z false a = anchorWeight z a := by
  cases a <;> simp [edgeWeight, colorDist, anchorWeight]

/-- The chord polynomial equals the normalized global Plücker coordinate,
using only actual initial sides and triangles from its extracted trace. -/
theorem ArcTrace.cPolynomial_eq_det {b lo hi : ℕ} (tr : ArcTrace 0 b)
    (hlo : 0 < lo) (V : ℕ → ℝ × ℝ) (q z : ℝ) (hq : q*z^2=1)
    (hs : ∀ i j, (i,j) ∈ tr.startEdges →
      det2 (V i) (V j) = edgeWeight z (cutColor lo hi i) (cutColor lo hi j))
    (ht : ∀ i j k, (i,j,k) ∈ tr.triangles →
      det2 (V i) (V j) = edgeWeight z (cutColor lo hi i) (cutColor lo hi j) ∧
      det2 (V j) (V k) = edgeWeight z (cutColor lo hi j) (cutColor lo hi k) ∧
      det2 (V i) (V k) = edgeWeight z (cutColor lo hi i) (cutColor lo hi k)) :
    det2 (V 0) (V b) = anchorWeight z (cutColor lo hi b) *
      (tr.cPolynomial lo hi).eval q := by
  have hz : z ≠ 0 := by intro h; simp [h] at hq
  have h0 := cutColor_zero (hi := hi) hlo
  cases tr with
  | initial =>
    have he := hs 0 b (by simp [ArcTrace.startEdges])
    simpa [ArcTrace.cPolynomial, h0, edgeWeight_false] using he
  | crossed u v hau hub hbv strip =>
    have hu := hs 0 u (by simp [ArcTrace.startEdges])
    have hv := hs 0 v (by simp [ArcTrace.startEdges])
    simp only [h0, edgeWeight_false] at hu hv
    have hraw := strip.ordinary_eq_det V 0 z hz
      (fun i j k h => ht i j k (by simp [ArcTrace.triangles,h]))
    have hnorm := strip.ordinary_eq_normalized (lo := lo) (hi := hi)
      q z hq (Polynomial.C 1) (Polynomial.C 1)
    simp only [Polynomial.eval_C, mul_one] at hnorm
    rw [hu,hv] at hraw
    exact hraw.symm.trans hnorm

/-- Coherence with ordinary Ptolemy for every chord of the initial polygon. -/
theorem Triangulation.cPolynomial_eq_det {n lo hi : ℕ} (T : Triangulation 0 n)
    (hlo : 0 < lo) (V : ℕ → ℝ × ℝ) (q z : ℝ) (hq : q*z^2=1)
    (hV : ∀ i j, (i,j) ∈ T.edges →
      det2 (V i) (V j) = edgeWeight z (cutColor lo hi i) (cutColor lo hi j))
    (b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) :
    det2 (V 0) (V b) = anchorWeight z (cutColor lo hi b) *
      (T.cPolynomial lo hi b hb0 hbn).eval q := by
  apply ArcTrace.cPolynomial_eq_det _ hlo V q z hq
  · intro i j h
    exact hV i j (T.arcTrace_startEdges_subset b hb0 hbn h)
  · intro i j k h
    have hT := T.arcTrace_triangles_subset b hb0 hbn h
    obtain ⟨hij,hjk,hik⟩ := T.mem_triangles_edges hT
    exact ⟨hV i j hij, hV j k hjk, hV i k hik⟩

/-- An unconditional existence statement: all computed chord polynomials
belong to one coherent global ordinary-lambda realization. -/
theorem Triangulation.exists_normalized_realization {n lo hi : ℕ}
    (T : Triangulation 0 n) (hlo : 0 < lo) (q z : ℝ) (hq : q*z^2=1) :
    ∃ V : ℕ → ℝ × ℝ,
      (∀ i j, (i,j) ∈ T.edges →
        det2 (V i) (V j) = edgeWeight z (cutColor lo hi i) (cutColor lo hi j)) ∧
      ∀ b (hb0 : 0 < b) (hbn : b ≤ n),
        det2 (V 0) (V b) = anchorWeight z (cutColor lo hi b) *
          (T.cPolynomial lo hi b hb0 hbn).eval q := by
  have hz : z ≠ 0 := by intro h; simp [h] at hq
  obtain ⟨V,hV⟩ := T.exists_edge_realization lo hi z hz
  exact ⟨V,hV,fun b hb0 hbn => T.cPolynomial_eq_det hlo V q z hq hV b hb0 hbn⟩

/-- Positive initial lambda lengths force positivity of every polygon
Plücker coordinate. This justifies all divisions along every flip path. -/
theorem Triangulation.det_pos_of_edge_pos {a b : ℕ} (T : Triangulation a b)
    (V : ℕ → ℝ × ℝ)
    (hE : ∀ i j, (i,j) ∈ T.edges → 0 < det2 (V i) (V j)) :
    ∀ i j, a ≤ i → i < j → j ≤ b → 0 < det2 (V i) (V j) := by
  induction T with
  | edge a =>
    intro i j hai hij hja
    have hi : i = a := by omega
    have hj : j = a+1 := by omega
    subst i; subst j
    exact hE a (a+1) (by simp [Triangulation.edges])
  | @split a b w haw hwb left right ihl ihr =>
    have hEL : ∀ i j, (i,j) ∈ left.edges → 0 < det2 (V i) (V j) := by
      intro i j h
      exact hE i j (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
    have hER : ∀ i j, (i,j) ∈ right.edges → 0 < det2 (V i) (V j) := by
      intro i j h
      exact hE i j (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
    have hL := ihl hEL
    have hR := ihr hER
    have hAW : 0 < det2 (V a) (V w) := hEL a w left.root_mem_edges
    have hWB : 0 < det2 (V w) (V b) := hER w b right.root_mem_edges
    have hAB : 0 < det2 (V a) (V b) := hE a b (Triangulation.root_mem_edges _)
    intro i j hai hij hjb
    by_cases hjw : j ≤ w
    · exact hL i j hai hij hjw
    by_cases hwi : w ≤ i
    · exact hR i j hwi hij hjb
    have hiw : i < w := by omega
    have hwj : w < j := by omega
    have hAJ : 0 < det2 (V a) (V j) := by
      by_cases hj : j = b
      · simpa [hj] using hAB
      have hjb' : j < b := by omega
      have hWJ := hR w j (by omega) hwj hjb
      have hJB := hR j b (by omega) hjb' (by omega)
      have hP := det2_ptolemy (V a) (V w) (V j) (V b)
      have hpos : 0 < det2 (V a) (V j) * det2 (V w) (V b) := by
        rw [hP]
        exact add_pos (mul_pos hAW hJB) (mul_pos hWJ hAB)
      exact (mul_pos_iff_of_pos_right hWB).mp hpos
    by_cases hi : i = a
    · simpa [hi] using hAJ
    have hai' : a < i := by omega
    have hAI := hL a i (by omega) hai' (by omega)
    have hIW := hL i w hai hiw (by omega)
    have hWJ := hR w j (by omega) hwj hjb
    have hP := det2_ptolemy (V a) (V i) (V w) (V j)
    have hpos : 0 < det2 (V a) (V w) * det2 (V i) (V j) := by
      rw [hP]
      exact add_pos (mul_pos hAI hWJ) (mul_pos hIW hAJ)
    exact (mul_pos_iff_of_pos_left hAW).mp hpos

/-- Normalized global lambda coordinate of an arbitrary polygon chord. -/
noncomputable def normalizedPlucker (V : ℕ → ℝ × ℝ) (lo hi : ℕ) (z : ℝ)
    (i j : ℕ) : ℝ := det2 (V i) (V j) /
      edgeWeight z (cutColor lo hi i) (cutColor lo hi j)

theorem cut_quadrilateralColors {lo hi a b c d : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    QuadrilateralColors (cutColor lo hi a) (cutColor lo hi b)
      (cutColor lo hi c) (cutColor lo hi d) := by
  rintro ⟨hac,hbd,habn⟩
  cases ha : cutColor lo hi a with
  | false =>
    have hb : cutColor lo hi b = true := by
      cases hb : cutColor lo hi b <;> simp_all
    have hd : cutColor lo hi d = true := hbd.symm.trans hb
    have hc := cutColor_convex hbc.le hcd.le hb hd
    have hc0 : cutColor lo hi c = false := hac.symm.trans ha
    rw [hc0] at hc
    contradiction
  | true =>
    have hc : cutColor lo hi c = true := hac.symm.trans ha
    have hb := cutColor_convex hab.le hbc.le ha hc
    exact habn (ha.trans hb.symm)

theorem normalizedPlucker_exchange (V : ℕ → ℝ × ℝ) (lo hi a b c d : ℕ)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (q z : ℝ) (hq : q*z^2=1) :
    normalizedPlucker V lo hi z a c * normalizedPlucker V lo hi z b d =
      q ^ (quadShear (cutColor lo hi a) (cutColor lo hi b)
        (cutColor lo hi c) (cutColor lo hi d)).toNat *
        (normalizedPlucker V lo hi z a b * normalizedPlucker V lo hi z c d) +
      q ^ (-quadShear (cutColor lo hi a) (cutColor lo hi b)
        (cutColor lo hi c) (cutColor lo hi d)).toNat *
        (normalizedPlucker V lo hi z b c * normalizedPlucker V lo hi z a d) := by
  have hz : z ≠ 0 := by intro h; simp [h] at hq
  apply normalized_quad_exchange _ _ _ _ (cut_quadrilateralColors hab hbc hcd)
    q z _ _ _ _ _ _ hq
  have hcanc (i j : ℕ) : edgeWeight z (cutColor lo hi i) (cutColor lo hi j) *
      normalizedPlucker V lo hi z i j = det2 (V i) (V j) := by
    exact mul_div_cancel₀ _ (edgeWeight_ne_zero hz _ _)
  rw [hcanc a c, hcanc b d, hcanc a b, hcanc c d, hcanc b c]
  rw [edgeWeight_comm z (cutColor lo hi d) (cutColor lo hi a), hcanc a d]
  exact det2_ptolemy (V a) (V b) (V c) (V d)

theorem Triangulation.adjacent_mem_edges {a b : ℕ} (T : Triangulation a b)
    (i : ℕ) (hai : a ≤ i) (hib : i+1 ≤ b) : (i,i+1) ∈ T.edges := by
  induction T with
  | edge a =>
    have hi : i = a := by omega
    simp [hi,Triangulation.edges]
  | @split a b w haw hwb left right ihl ihr =>
    by_cases hiw : i < w
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihl hai (by omega)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (ihr (by omega) hib))

theorem exists_normalizing_parameter {q : ℝ} (hq : 0 < q) :
    ∃ z : ℝ, 0 < z ∧ q*z^2=1 := by
  refine ⟨(Real.sqrt q)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hq), ?_⟩
  rw [inv_pow, Real.sq_sqrt hq.le]
  exact mul_inv_cancel₀ (ne_of_gt hq)

theorem normalizedPlucker_initial {n lo hi : ℕ} (T : Triangulation 0 n)
    (V : ℕ → ℝ × ℝ) (z : ℝ) (hz : z ≠ 0)
    (hV : ∀ i j, (i,j) ∈ T.edges →
      det2 (V i) (V j) = edgeWeight z (cutColor lo hi i) (cutColor lo hi j))
    (i j : ℕ) (hij : (i,j) ∈ T.edges) : normalizedPlucker V lo hi z i j = 1 := by
  rw [normalizedPlucker, hV i j hij]
  exact div_self (edgeWeight_ne_zero hz _ _)

/-- For every positive frozen variable, the full global normalized model
exists, is positive on every chord, and realizes every target polynomial. -/
theorem Triangulation.exists_positive_normalized_realization {n lo hi : ℕ}
    (T : Triangulation 0 n) (hlo : 0 < lo) (q : ℝ) (hq : 0 < q) :
    ∃ z : ℝ, 0 < z ∧ q*z^2=1 ∧ ∃ V : ℕ → ℝ × ℝ,
      (∀ i j, (i,j) ∈ T.edges → normalizedPlucker V lo hi z i j = 1) ∧
      (∀ i j, i < j → j ≤ n → 0 < normalizedPlucker V lo hi z i j) ∧
      ∀ b (hb0 : 0 < b) (hbn : b ≤ n),
        normalizedPlucker V lo hi z 0 b = (T.cPolynomial lo hi b hb0 hbn).eval q := by
  obtain ⟨z,hz,hqz⟩ := exists_normalizing_parameter hq
  obtain ⟨V,hV⟩ := T.exists_edge_realization lo hi z (ne_of_gt hz)
  have hE : ∀ i j, (i,j) ∈ T.edges → 0 < det2 (V i) (V j) := by
    intro i j hij
    rw [hV i j hij]
    exact pow_pos hz _
  refine ⟨z,hz,hqz,V,?_,?_,?_⟩
  · intro i j hij
    exact normalizedPlucker_initial T V z (ne_of_gt hz) hV i j hij
  · intro i j hij hjn
    exact div_pos (T.det_pos_of_edge_pos V hE i j (by omega) hij hjn) (pow_pos hz _)
  · intro b hb0 hbn
    have he := T.cPolynomial_eq_det hlo V q z hqz hV b hb0 hbn
    have h0 := cutColor_zero (hi := hi) hlo
    have ha : anchorWeight z (cutColor lo hi b) ≠ 0 := by
      rw [← edgeWeight_false]
      exact edgeWeight_ne_zero (ne_of_gt hz) _ _
    unfold normalizedPlucker
    rw [he,h0,edgeWeight_false]
    field_simp

end KLL
