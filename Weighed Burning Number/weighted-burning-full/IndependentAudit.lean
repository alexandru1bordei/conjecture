import FullManuscript

/-! Independent applications of the final public interfaces at their exact
mathematical scope. These are compiled, axiom-audited and kernel-replayed. -/
namespace VertexWeightedBurning.IndependentAudit
open Formal Filter Topology Asymptotics

theorem full_certificate : Manuscript.Certificate := Manuscript.full_manuscript

theorem actual_real_ceiling_universal_claim_is_false :
    ¬ ∀ G : FiniteWeightedGraph, Connected G →
      Generic.CompletesIn G (⌈Real.sqrt (G.order * G.maxWeight : ℕ)⌉₊) :=
  Manuscript.real_ceiling_conjecture_false

theorem tree_and_size (m : ℕ) (hm : 0 < m) :
    (Structure.T m).IsTree ∧ Fintype.card (Vertex m) = 5 * m ∧
      (Structure.T m).edgeFinset.card = 5 * m - 1 ∧
      (∀ x, (Structure.T m).degree x ≤ 4) :=
  ⟨Structure.isTree hm, Structure.vertex_card m, Structure.edge_card hm,
    Structure.degree_le_four⟩

theorem exact_minimum_and_family_minimality :
    burningNumber T4 = 11 ∧
      (∀ B, Generic.CompletesIn T4 B ↔ 11 ≤ B) ∧
      (∀ (m w : ℕ) (hm : 0 < m) (hw : 0 < w),
        m < 4 ∨ m = 4 ∧ w < 5 →
          burningNumber (treeGraph m w hm hw) ≤ ceilSqrt (5 * m * w)) :=
  ⟨t4_burningNumber_eq_eleven, Generic.t4_legal_minimum,
    t4_minimal_within_uniform_family⟩

theorem real_asymptotic_claim :
    (4 : ℝ) / Real.sqrt 15 ≤ liminf normalizedBurning atTop ∧
      (1 : ℝ) < 4 / Real.sqrt 15 ∧
      Tendsto (fun t : ℕ => ((asymptoticGraph t).maxWeight : ℝ) /
        (asymptoticGraph t).order) atTop (𝓝 (4 / 15 : ℝ)) :=
  ⟨normalizedBurning_liminf_lower_bound, four_div_sqrt_fifteen_gt_one,
    tendsto_weight_order_ratio⟩

theorem all_center_graphs_are_covered {m w : ℕ} (C : SimpleGraph (Fin m))
    (hc : C.Connected) (hm : 0 < m) (hw : 0 < w) (h : 3 * w < 4 * m) :
    ∃ G : FiniteWeightedGraph, Connected G ∧ G.order = 5 * m ∧
      G.maxWeight = w ∧ 2 * w + 1 ≤ burningNumber G :=
  Generalization.remark8_exists C hc hm hw h

theorem literal_ball_and_rounding :
    ManuscriptDetails.t4RadiusTwoBall.card = 12 ∧
      (103275 / 100000 : ℝ) < 4 / Real.sqrt 15 ∧
        (4 : ℝ) / Real.sqrt 15 < 103285 / 100000 :=
  ⟨ManuscriptDetails.t4_radius_two_ball_card,
    ManuscriptDetails.four_decimal_rounding.1,
    ManuscriptDetails.four_decimal_rounding.2⟩

end VertexWeightedBurning.IndependentAudit
