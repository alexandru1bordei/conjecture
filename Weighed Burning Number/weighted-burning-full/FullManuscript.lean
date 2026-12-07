import GraphStructure
import Minimality
import Asymptotics
import Distances
import GenericDynamics
import Generalization
import ManuscriptDetails

/-!
# A closed certificate for the mathematical claims in the supplied manuscript

The original PDF is preserved in review/original-manuscript.pdf. This module
assembles its definitions, graph structure, lower bound, counterexample,
minimality, infinite gaps, real asymptotics, and arbitrary-center extension.
Each field is a conclusion proved in the imported development, not an extra
hypothesis supplied to the certificate.
-/

open Filter Topology Asymptotics

namespace VertexWeightedBurning.Manuscript
open Formal

/-- The finite weighted instance and mathlib's structural graph are identical. -/
theorem model_graph_eq (m w : ℕ) (hm : 0 < m) (hw : 0 < w) :
    asSimpleGraph (treeGraph m w hm hw) = Structure.T m := by
  apply SimpleGraph.ext
  rfl

/-- Every main mathematical assertion is exposed at its actual universal scope. -/
structure Certificate : Prop where
  legal_process : ∀ G : FiniteWeightedGraph, ∀ B : ℕ,
    burningNumber G ≤ B ↔ Generic.CompletesIn G B
  distance_cover : ∀ (G : FiniteWeightedGraph) (hc : Connected G) (B : ℕ),
    Generic.CompletesIn G B ↔
      ∃ sources : Fin B → G.V, ∀ y, ∃ i : Fin B,
        weightedDistance G hc (sources i) y ≤ B - 1 - i.val
  uniform_distance : ∀ (G : FiniteWeightedGraph) (hc : Connected G) (w : ℕ),
    (∀ v, G.weight v = w) → ∀ x y,
      weightedDistance G hc x y = w * (asSimpleGraph G).dist x y
  uniform_ball : ∀ (G : FiniteWeightedGraph) (hc : Connected G) (w : ℕ),
    (∀ v, G.weight v = w) → 0 < w → ∀ x y r,
      weightedDistance G hc x y ≤ r ↔ (asSimpleGraph G).dist x y ≤ r / w
  real_ceiling : ∀ n : ℕ, ceilSqrt n = ⌈Real.sqrt (n : ℝ)⌉₊
  model_graph : ∀ (m w : ℕ) (hm : 0 < m) (hw : 0 < w),
    asSimpleGraph (treeGraph m w hm hw) = Structure.T m
  vertex_count : ∀ m : ℕ, Fintype.card (Vertex m) = 5 * m
  noncenter_count : ∀ m : ℕ, (Structure.noncenters m).card = 4 * m
  tree_property : ∀ m : ℕ, 0 < m → (Structure.T m).IsTree
  edge_count : ∀ m : ℕ, 0 < m →
    (Structure.T m).edgeFinset.card = 4 * m + (m - 1)
  degree_bound : ∀ m : ℕ, ∀ x : Vertex m, (Structure.T m).degree x ≤ 4
  degree_sharp : ∀ m : ℕ, 3 ≤ m → (Structure.T m).maxDegree = 4
  neighborhood_count : ∀ m : ℕ, ∀ x : Vertex m,
    (insert x ((Structure.T m).neighborFinset x) ∩ Structure.noncenters m).card = 2
  lower_bound : ∀ (m w : ℕ) (hm : 0 < m) (hw : 0 < w),
    3 * w < 4 * m → 2 * w + 1 ≤ burningNumber (treeGraph m w hm hw)
  exact_example : Connected T4 ∧ T4.order = 20 ∧ T4.maxWeight = 5 ∧
    burningNumber T4 = 11 ∧ ceilSqrt (T4.order * T4.maxWeight) = 10
  exact_legal_example : ∀ B : ℕ, Generic.CompletesIn T4 B ↔ 11 ≤ B
  minimality : ∀ (m w : ℕ) (hm : 0 < m) (hw : 0 < w),
    m < 4 ∨ m = 4 ∧ w < 5 →
      burningNumber (treeGraph m w hm hw) ≤ ceilSqrt (5 * m * w)
  universal_refutation : ¬ Generic.PhysicalConjecture3_3
  infinite_family : ∀ k : ℕ,
    let t := k + 1
    let m := 3 * t + 1
    let w := 4 * t + 1
    let G := treeGraph m w (by omega) (by omega)
    ceilSqrt (G.order * G.maxWeight) < burningNumber G
  unbounded_gap : ∀ s : ℕ,
    let m := 12 * s + 31
    let w := 16 * s + 41
    let G := treeGraph m w (by omega) (by omega)
    ceilSqrt (G.order * G.maxWeight) + (s + 3) ≤ burningNumber G
  lower_envelope_limit : Tendsto lowerEnvelope atTop (𝓝 (4 / Real.sqrt 15))
  real_liminf : (4 : ℝ) / Real.sqrt 15 ≤ liminf normalizedBurning atTop
  separation_gt_one : (1 : ℝ) < 4 / Real.sqrt 15
  weight_ratio : Tendsto (fun t : ℕ => ((asymptoticGraph t).maxWeight : ℝ) /
    (asymptoticGraph t).order) atTop (𝓝 (4 / 15 : ℝ))
  weight_not_little_o :
    ¬ (fun t : ℕ => ((asymptoticGraph t).maxWeight : ℝ)) =o[atTop]
      (fun t : ℕ => ((asymptoticGraph t).order : ℝ))
  no_unrestricted_asymptotic_bound :
    ¬ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∀ G : FiniteWeightedGraph, G.order = n → Connected G →
        (burningNumber G : ℝ) ≤ (1 + ε n) * Real.sqrt (n * G.maxWeight : ℕ)
  arbitrary_centers : ∀ {m w : ℕ} (C : SimpleGraph (Fin m)), C.Connected →
    ∀ (hm : 0 < m) (hw : 0 < w), 3 * w < 4 * m →
      Connected (Generalization.weightedExtension C w hm hw) ∧
      2 * w + 1 ≤ burningNumber (Generalization.weightedExtension C w hm hw)

/-- Closed full-manuscript certificate. No mathematical claim from the PDF
is supplied as a hypothesis to this theorem. Literal witness-set and polynomial
identities are additionally proved in `ManuscriptDetails`. -/
theorem full_manuscript : Certificate where
  legal_process := Generic.burningNumber_le_iff_legal
  distance_cover := Generic.completion_iff_distance_balls
  uniform_distance := weightedDistance_uniform
  uniform_ball := uniform_weighted_ball
  real_ceiling := ceilSqrt_eq_real_ceiling
  model_graph := model_graph_eq
  vertex_count := Structure.vertex_card
  noncenter_count := Structure.noncenter_card
  tree_property := fun _ hm => Structure.isTree hm
  edge_count := fun _ hm => Structure.edge_card_construction hm
  degree_bound := fun _ x => Structure.degree_le_four x
  degree_sharp := fun _ hm => Structure.maxDegree_eq_four hm
  neighborhood_count := fun _ x => Structure.closed_noncenter_card x
  lower_bound := treeGraph_burning_lower_bound
  exact_example := t4_counterexample_data
  exact_legal_example := Generic.t4_legal_minimum
  minimality := t4_minimal_within_uniform_family
  universal_refutation := Generic.physical_conjecture_false
  infinite_family := infinite_family_ceiling_violation
  unbounded_gap := unbounded_ceiling_gap
  lower_envelope_limit := tendsto_lowerEnvelope_exact
  real_liminf := normalizedBurning_liminf_lower_bound
  separation_gt_one := four_div_sqrt_fifteen_gt_one
  weight_ratio := tendsto_weight_order_ratio
  weight_not_little_o := maxWeight_not_isLittleO_order
  no_unrestricted_asymptotic_bound := no_unrestricted_order_error
  arbitrary_centers := by
    intro m w C hc hm hw h
    exact ⟨Generalization.connected C hc hm hw,
      Generalization.burning_lower_bound C hm hw h⟩

/-- The literal real-square-root ceiling version of the source conjecture,
with the fully generic legal process as its conclusion. -/
theorem real_ceiling_conjecture_false :
    ¬ ∀ G : FiniteWeightedGraph, Connected G →
      Generic.CompletesIn G (⌈Real.sqrt (G.order * G.maxWeight : ℕ)⌉₊) := by
  intro h
  apply Generic.physical_conjecture_false
  intro G hc
  rw [ceilSqrt_eq_real_ceiling]
  exact h G hc

/-- The displayed contradiction uses the actual real square root and ceiling. -/
theorem t4_real_counterexample :
    burningNumber T4 = 11 ∧
      ⌈Real.sqrt (T4.order * T4.maxWeight : ℕ)⌉₊ = 10 := by
  refine ⟨t4_burningNumber_eq_eleven, ?_⟩
  rw [← ceilSqrt_eq_real_ceiling]
  exact t4_counterexample_data.2.2.2.2

#print axioms full_manuscript
#print axioms real_ceiling_conjecture_false
#print axioms t4_real_counterexample

end VertexWeightedBurning.Manuscript
