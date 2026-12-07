import Mathlib
import GraphStructure
import Distances

/-! Exact finite ball, source-radius table, and polynomial identities displayed
in the proofs of Corollaries 6 and 7. Finite computations concern adjacency;
the ball statements themselves use Mathlib's actual shortest-path distance. -/

namespace VertexWeightedBurning.Formal.ManuscriptDetails

open Finset

private theorem dist_le_two_iff {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) (x y : V) :
    G.dist x y ≤ 2 ↔ x = y ∨ G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
    have hlen : p.length ≤ 2 := hp ▸ h
    cases p with
    | nil => exact Or.inl rfl
    | @cons x z y hx p =>
      cases p with
      | nil => exact Or.inr (Or.inl hx)
      | @cons z q y hz p =>
        cases p with
        | nil => exact Or.inr (Or.inr ⟨z, hx, hz⟩)
        | cons => simp only [SimpleGraph.Walk.length_cons] at hlen; omega
  · rintro (rfl | ha | ⟨z, hxz, hzy⟩)
    · simp
    · exact (SimpleGraph.dist_le (.cons ha .nil)).trans (by simp)
    · exact SimpleGraph.dist_le (.cons hxz (.cons hzy .nil))

/-- Manuscript vertex `c₂` (the Lean block indices begin at zero). -/
def c₂ : Vertex 4 := (1, .c)

/-- All of block 2, the three central vertices in each adjacent block, and `c₄`. -/
def t4ListedTwelve : Finset (Vertex 4) :=
  {(1, .v1), (1, .u1), (1, .c), (1, .u2), (1, .v2),
    (0, .c), (0, .u1), (0, .u2),
    (2, .c), (2, .u1), (2, .u2), (3, .c)}

private theorem t4_two_step_enumeration : ∀ y : Vertex 4,
    (c₂ = y ∨ (Structure.T 4).Adj c₂ y ∨
      ∃ z, (Structure.T 4).Adj c₂ z ∧ (Structure.T 4).Adj z y) ↔
        y ∈ t4ListedTwelve := by decide

/-- The ordinary closed radius-2 ball defined by shortest-path distance. -/
noncomputable def t4RadiusTwoBall : Finset (Vertex 4) := by
  classical
  exact univ.filter (fun y => (Structure.T 4).dist c₂ y ≤ 2)

theorem t4_radius_two_ball_eq : t4RadiusTwoBall = t4ListedTwelve := by
  classical
  ext y
  simp only [t4RadiusTwoBall, mem_filter, mem_univ, true_and]
  rw [dist_le_two_iff _ (Structure.connected (by decide))]
  exact t4_two_step_enumeration y

theorem t4_radius_two_ball_card : t4RadiusTwoBall.card = 12 := by
  rw [t4_radius_two_ball_eq]
  decide

/-- Every radius `⌊(11-(i+1))/5⌋` in the displayed eleven-source cover. -/
theorem t4_all_floor_radii : ∀ i : Fin 11,
    (11 - (i.val + 1)) / 5 =
      if i.val = 0 then 2 else if i.val ≤ 5 then 1 else 0 := by decide

/-- The displayed sequence `(c₂,u₄₁,u₄₂,v₁₁,v₁₂,v₃₁,v₃₂,c₁,c₁,c₁,c₁)`. -/
def displayedSources : Fin 11 → Vertex 4 :=
  ![(1, .c), (3, .u1), (3, .u2), (0, .v1), (0, .v2),
    (2, .v1), (2, .v2), (0, .c), (0, .c), (0, .c), (0, .c)]

theorem t4_displayed_sources_eq_s4 : displayedSources = s4 := by
  funext i
  exact (show ∀ i : Fin 11, displayedSources i = s4 i by decide) i

/-- A finite adjacency certificate; every alternative constructs a genuine
walk of at most the indicated floor radius. -/
private theorem t4_small_path_certificate : ∀ y : Vertex 4, ∃ i : Fin 11,
    let r := (11 - (i.val + 1)) / 5
    displayedSources i = y ∨
      (1 ≤ r ∧ (Structure.T 4).Adj (displayedSources i) y) ∨
      (2 ≤ r ∧ ∃ z, (Structure.T 4).Adj (displayedSources i) z ∧
        (Structure.T 4).Adj z y) := by decide

theorem t4_displayed_floor_cover (y : Vertex 4) : ∃ i : Fin 11,
    (Structure.T 4).dist (displayedSources i) y ≤ (11 - (i.val + 1)) / 5 := by
  obtain ⟨i, hi⟩ := t4_small_path_certificate y
  refine ⟨i, ?_⟩
  rcases hi with h | ⟨hr, ha⟩ | ⟨hr, z, hxz, hzy⟩
  · rw [h, SimpleGraph.dist_self]
    exact Nat.zero_le _
  · exact (SimpleGraph.dist_le (.cons ha .nil)).trans hr
  · exact (SimpleGraph.dist_le (.cons hxz (.cons hzy .nil))).trans hr

theorem t4_s4_floor_cover (y : Vertex 4) : ∃ i : Fin 11,
    (Structure.T 4).dist (s4 i) y ≤ (11 - (i.val + 1)) / 5 := by
  simpa only [t4_displayed_sources_eq_s4] using t4_displayed_floor_cover y

/-- The first displayed numerator difference, with real subtraction. -/
theorem infinite_family_square_difference (t : ℕ) :
    (8 * (t : ℝ) + 2) ^ 2 - (((5 * (3 * t + 1)) * (4 * t + 1) : ℕ) : ℝ) =
      (4 * (t : ℝ) + 1) * ((t : ℝ) - 1) := by
  push_cast
  ring

theorem infinite_family_square_difference_nonneg (t : ℕ) (ht : 1 ≤ t) :
    0 ≤ (8 * (t : ℝ) + 2) ^ 2 -
      (((5 * (3 * t + 1)) * (4 * t + 1) : ℕ) : ℝ) := by
  rw [infinite_family_square_difference]
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  exact mul_nonneg (by positivity) (sub_nonneg.mpr ht')

/-- The second displayed numerator difference, with real subtraction. -/
theorem gap_square_difference (s : ℕ) :
    (31 * (s : ℝ) + 80) ^ 2 -
      (((5 * (12 * s + 31)) * (16 * s + 41) : ℕ) : ℝ) =
      (s : ℝ) ^ 2 + 20 * s + 45 := by
  push_cast
  ring

theorem gap_square_difference_pos (s : ℕ) :
    0 < (31 * (s : ℝ) + 80) ^ 2 -
      (((5 * (12 * s + 31)) * (16 * s + 41) : ℕ) : ℝ) := by
  rw [gap_square_difference]
  positivity

/-- The exact constant lies in the rounding interval for `1.0328` to four
decimal places. -/
theorem four_decimal_rounding :
    (103275 / 100000 : ℝ) < 4 / Real.sqrt 15 ∧
      (4 : ℝ) / Real.sqrt 15 < 103285 / 100000 := by
  have hs : 0 < Real.sqrt (15 : ℝ) := by positivity
  constructor
  · apply (lt_div_iff₀ hs).2
    have hroot : Real.sqrt (15 : ℝ) < 400000 / 103275 :=
      (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
    nlinarith
  · apply (div_lt_iff₀ hs).2
    have hroot : (400000 / 103285 : ℝ) < Real.sqrt 15 :=
      (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    nlinarith

#print axioms t4_radius_two_ball_eq
#print axioms t4_displayed_floor_cover
#print axioms infinite_family_square_difference
#print axioms gap_square_difference_pos
#print axioms four_decimal_rounding

end VertexWeightedBurning.Formal.ManuscriptDetails
