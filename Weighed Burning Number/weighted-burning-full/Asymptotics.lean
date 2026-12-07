import Mathlib
import FormalConsequences

/-!
# Real asymptotic consequences of the counterexample family

The graph `asymptoticGraph t` is the uniformly weighted tree with
`m = 3t + 1` and `w = 4t + 1`.  Its normalized burning number is bounded
below by an explicitly convergent real sequence.  All limits are along
the natural numbers tending to infinity.
-/

open Filter Topology Asymptotics

namespace VertexWeightedBurning.Formal

abbrev asymptoticGraph (t : ℕ) : FiniteWeightedGraph :=
  treeGraph (3 * t + 1) (4 * t + 1) (by omega) (by omega)

theorem asymptoticGraph_connected (t : ℕ) : Connected (asymptoticGraph t) :=
  treeGraph_connected _ _ _ _

@[simp] theorem asymptoticGraph_order (t : ℕ) :
    (asymptoticGraph t).order = 15 * t + 5 := by
  change 5 * (3 * t + 1) = _
  omega

@[simp] theorem asymptoticGraph_maxWeight (t : ℕ) :
    (asymptoticGraph t).maxWeight = 4 * t + 1 := rfl

theorem tendsto_asymptoticGraph_order :
    Tendsto (fun t : ℕ => (asymptoticGraph t).order) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop n] with t ht
  omega

/-- The actual burning minimum normalized by the proposed square-root scale. -/
noncomputable def normalizedBurning (t : ℕ) : ℝ :=
  (burningNumber (asymptoticGraph t) : ℝ) /
    Real.sqrt ((asymptoticGraph t).order * (asymptoticGraph t).maxWeight : ℕ)

/-- The explicit lower envelope in Corollary 7. -/
noncomputable def lowerEnvelope (t : ℕ) : ℝ :=
  (8 * (t : ℝ) + 3) / Real.sqrt (60 * (t : ℝ) ^ 2 + 35 * t + 5)

theorem asymptoticGraph_scale (t : ℕ) :
    ((asymptoticGraph t).order * (asymptoticGraph t).maxWeight : ℝ) =
      60 * (t : ℝ) ^ 2 + 35 * t + 5 := by
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem asymptoticGraph_scale_pos (t : ℕ) :
    0 < Real.sqrt ((asymptoticGraph t).order *
      (asymptoticGraph t).maxWeight : ℕ) := by
  apply Real.sqrt_pos.2
  positivity

theorem lowerEnvelope_le_normalizedBurning {t : ℕ} (ht : 1 ≤ t) :
    lowerEnvelope t ≤ normalizedBurning t := by
  have hb := treeGraph_burning_lower_bound (3 * t + 1) (4 * t + 1)
    (by omega) (by omega) (by omega)
  change 2 * (4 * t + 1) + 1 ≤ burningNumber (asymptoticGraph t) at hb
  have hb' : (8 * (t : ℝ) + 3) ≤ (burningNumber (asymptoticGraph t) : ℝ) := by
    exact_mod_cast (show 8 * t + 3 ≤ burningNumber (asymptoticGraph t) by omega)
  unfold lowerEnvelope normalizedBurning
  have hs := asymptoticGraph_scale t
  push_cast at hs ⊢
  rw [hs]
  exact div_le_div_of_nonneg_right hb' (Real.sqrt_nonneg _)

/-- Rescaling numerator and both factors under the square root by a positive
number leaves the normalized ratio unchanged. -/
private theorem ratio_sqrt_rescale (a b d c : ℝ) (hbd : 0 ≤ b * d) (hc : 0 < c) :
    (a / c) / Real.sqrt ((b / c) * (d / c)) = a / Real.sqrt (b * d) := by
  rw [div_mul_div_comm, Real.sqrt_div hbd, Real.sqrt_mul_self hc.le]
  exact div_div_div_cancel_right₀ hc.ne' a (Real.sqrt (b * d))

theorem tendsto_lowerEnvelope :
    Tendsto lowerEnvelope atTop (𝓝 (8 / Real.sqrt 60)) := by
  have hn := tendsto_add_mul_div_add_mul_atTop_nhds (3 : ℝ) 1 8 (d := 1) one_ne_zero
  have ho := tendsto_add_mul_div_add_mul_atTop_nhds (5 : ℝ) 1 15 (d := 1) one_ne_zero
  have hw := tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) 1 4 (d := 1) one_ne_zero
  have hlim := hn.div (ho.mul hw).sqrt (by positivity : Real.sqrt ((15 : ℝ) / 1 * (4 / 1)) ≠ 0)
  norm_num only [div_one, Nat.cast_one, mul_one] at hlim
  convert hlim using 1
  · ext t
    change (8 * (t : ℝ) + 3) / Real.sqrt (60 * (t : ℝ) ^ 2 + 35 * t + 5) =
      ((3 + 8 * (t : ℝ)) / (1 + 1 * t)) /
        Real.sqrt (((5 + 15 * (t : ℝ)) / (1 + 1 * t)) *
          ((1 + 4 * (t : ℝ)) / (1 + 1 * t)))
    rw [ratio_sqrt_rescale _ _ _ _ (by positivity) (by positivity)]
    have hnum : 8 * (t : ℝ) + 3 = 3 + 8 * t := by ring
    have hden : 60 * (t : ℝ) ^ 2 + 35 * t + 5 =
        (5 + 15 * (t : ℝ)) * (1 + 4 * t) := by ring
    rw [hnum, hden]

theorem eight_div_sqrt_sixty_eq_four_div_sqrt_fifteen :
    (8 : ℝ) / Real.sqrt 60 = 4 / Real.sqrt 15 := by
  have hs : Real.sqrt (60 : ℝ) = 2 * Real.sqrt 15 := by
    calc
      Real.sqrt (60 : ℝ) = Real.sqrt (4 * 15) := by norm_num
      _ = Real.sqrt 4 * Real.sqrt 15 := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt 15 := by norm_num
  rw [hs]
  ring

theorem four_div_sqrt_fifteen_gt_one : (1 : ℝ) < 4 / Real.sqrt 15 := by
  apply (lt_div_iff₀ (by positivity : 0 < Real.sqrt (15 : ℝ))).2
  have hs := (Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 15) (by norm_num : (0 : ℝ) ≤ 4)).2
    (by norm_num : (15 : ℝ) < 4 ^ 2)
  simpa using hs

/-- A rationally certified decimal enclosure for the constant printed as 1.0328. -/
theorem four_div_sqrt_fifteen_decimal_bounds :
    (10327 / 10000 : ℝ) < 4 / Real.sqrt 15 ∧
      (4 : ℝ) / Real.sqrt 15 < 10329 / 10000 := by
  have hs : 0 < Real.sqrt (15 : ℝ) := by positivity
  constructor
  · apply (lt_div_iff₀ hs).2
    have hroot : Real.sqrt (15 : ℝ) < 40000 / 10327 :=
      (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
    nlinarith
  · apply (div_lt_iff₀ hs).2
    have hroot : (40000 / 10329 : ℝ) < Real.sqrt 15 :=
      (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    nlinarith

theorem tendsto_lowerEnvelope_exact :
    Tendsto lowerEnvelope atTop (𝓝 (4 / Real.sqrt 15)) := by
  rw [← eight_div_sqrt_sixty_eq_four_div_sqrt_fifteen]
  exact tendsto_lowerEnvelope

theorem normalizedBurning_nonneg (t : ℕ) : 0 ≤ normalizedBurning t := by
  unfold normalizedBurning
  positivity

/-- A uniform upper bound supplies the boundedness required by real-valued
`Filter.liminf`; it does not assert that the burning ratio converges. -/
theorem normalizedBurning_le_five (t : ℕ) : normalizedBurning t ≤ 5 := by
  have hb : burningNumber (asymptoticGraph t) ≤ (asymptoticGraph t).order :=
    (burningNumber_le_iff _ _).2 (coversIn_order _)
  have hb' : (burningNumber (asymptoticGraph t) : ℝ) ≤ (15 : ℝ) * t + 5 := by
    exact_mod_cast (asymptoticGraph_order t ▸ hb)
  have hs : (4 : ℝ) * t + 1 ≤
      Real.sqrt ((asymptoticGraph t).order * (asymptoticGraph t).maxWeight : ℕ) := by
    apply Real.le_sqrt_of_sq_le
    push_cast
    nlinarith [show (0 : ℝ) ≤ t by positivity]
  unfold normalizedBurning
  apply (div_le_iff₀ (asymptoticGraph_scale_pos t)).2
  nlinarith [show (0 : ℝ) ≤ t by positivity]

theorem normalizedBurning_liminf_lower_bound :
    (4 : ℝ) / Real.sqrt 15 ≤ liminf normalizedBurning atTop := by
  rw [← tendsto_lowerEnvelope_exact.liminf_eq]
  apply liminf_le_liminf
  · filter_upwards [eventually_ge_atTop 1] with t ht
    exact lowerEnvelope_le_normalizedBurning ht
  · exact tendsto_lowerEnvelope_exact.isBoundedUnder_ge
  · exact isCoboundedUnder_ge_of_le atTop normalizedBurning_le_five

theorem normalizedBurning_liminf_gt_one :
    (1 : ℝ) < liminf normalizedBurning atTop :=
  lt_of_lt_of_le four_div_sqrt_fifteen_gt_one normalizedBurning_liminf_lower_bound

theorem normalizedBurning_not_tendsto_one :
    ¬ Tendsto normalizedBurning atTop (𝓝 1) := by
  intro h
  have hlt := normalizedBurning_liminf_gt_one
  rw [h.liminf_eq] at hlt
  exact (lt_irrefl (1 : ℝ)) hlt

theorem tendsto_weight_order_ratio :
    Tendsto (fun t : ℕ => ((asymptoticGraph t).maxWeight : ℝ) /
      (asymptoticGraph t).order) atTop (𝓝 (4 / 15 : ℝ)) := by
  convert (tendsto_add_mul_div_add_mul_atTop_nhds (1 : ℝ) 5 4 (d := 15)
    (by norm_num)) using 1
  ext t
  push_cast
  congr 1 <;> ring

theorem maxWeight_not_isLittleO_order :
    ¬ (fun t : ℕ => ((asymptoticGraph t).maxWeight : ℝ)) =o[atTop]
      (fun t : ℕ => ((asymptoticGraph t).order : ℝ)) := by
  intro h
  have heq := tendsto_nhds_unique tendsto_weight_order_ratio h.tendsto_div_nhds_zero
  norm_num at heq

/-- No error tending to zero can make the proposed relative bound hold even
eventually on this one connected family. -/
theorem no_vanishing_relative_error :
    ¬ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ t in atTop, (burningNumber (asymptoticGraph t) : ℝ) ≤
        (1 + ε t) * Real.sqrt ((asymptoticGraph t).order *
          (asymptoticGraph t).maxWeight : ℕ) := by
  rintro ⟨ε, hε, hbound⟩
  have henv : ∀ᶠ t in atTop, lowerEnvelope t ≤ 1 + ε t := by
    filter_upwards [hbound, eventually_ge_atTop 1] with t hb ht
    exact (lowerEnvelope_le_normalizedBurning ht).trans
      ((div_le_iff₀ (asymptoticGraph_scale_pos t)).2 hb)
  have hlim : Tendsto (fun t => (1 : ℝ) + ε t) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hε
  have hle := le_of_tendsto_of_tendsto tendsto_lowerEnvelope_exact hlim henv
  exact (not_le_of_gt four_div_sqrt_fifteen_gt_one) hle

/-- Consequently there is no universal `(1 + o(1)) √(n wmax)` bound for
connected positively weighted graphs when the error depends only on order.
The condition `wmax = o(n)` therefore cannot simply be omitted. -/
theorem no_unrestricted_order_error :
    ¬ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ G : FiniteWeightedGraph, G.order = n → Connected G →
        (burningNumber G : ℝ) ≤ (1 + ε n) * Real.sqrt (n * G.maxWeight : ℕ) := by
  rintro ⟨ε, hε, hbound⟩
  apply no_vanishing_relative_error
  refine ⟨fun t => ε (asymptoticGraph t).order,
    hε.comp tendsto_asymptoticGraph_order, ?_⟩
  filter_upwards [tendsto_asymptoticGraph_order.eventually hbound] with t ht
  exact ht (asymptoticGraph t) rfl (asymptoticGraph_connected t)

#print axioms tendsto_lowerEnvelope_exact
#print axioms normalizedBurning_liminf_lower_bound
#print axioms maxWeight_not_isLittleO_order
#print axioms no_vanishing_relative_error
#print axioms no_unrestricted_order_error

end VertexWeightedBurning.Formal
