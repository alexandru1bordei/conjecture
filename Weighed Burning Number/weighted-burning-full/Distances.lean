import Mathlib
import FormalConsequences

/-! Weighted distances, ordinary graph distances, and the manuscript's ball formula. -/
namespace VertexWeightedBurning.Formal

namespace GraphWalk

def length {G : FiniteWeightedGraph} : {x y : G.V} → GraphWalk G x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ p => p.length + 1

theorem weight_uniform {G : FiniteWeightedGraph} (w : ℕ)
    (hw : ∀ v, G.weight v = w) {x y : G.V} (p : GraphWalk G x y) :
    p.weight = w * p.length := by
  induction p with
  | nil => simp [weight, length]
  | cons h p ih => simp [weight, length, hw, ih, Nat.mul_add, Nat.add_comm]

end GraphWalk

/-- The actual least weight of a walk; connectivity supplies a witness. -/
noncomputable def weightedDistance (G : FiniteWeightedGraph) (hc : Connected G)
    (x y : G.V) : ℕ :=
  leastWitness (fun n => ∃ p : GraphWalk G x y, p.weight = n)
    (by obtain ⟨p⟩ := hc x y; exact ⟨p.weight, p, rfl⟩)

theorem exists_walk_weight_eq_distance (G : FiniteWeightedGraph) (hc : Connected G)
    (x y : G.V) : ∃ p : GraphWalk G x y, p.weight = weightedDistance G hc x y := by
  unfold weightedDistance
  exact (leastWitness_spec (fun n => ∃ p : GraphWalk G x y, p.weight = n) _).1

theorem weightedDistance_le_walk (G : FiniteWeightedGraph) (hc : Connected G)
    {x y : G.V} (p : GraphWalk G x y) : weightedDistance G hc x y ≤ p.weight :=
  (leastWitness_spec _ _).2 p.weight ⟨p, rfl⟩

theorem weightedDistance_le_iff (G : FiniteWeightedGraph) (hc : Connected G)
    (x y : G.V) (r : ℕ) :
    weightedDistance G hc x y ≤ r ↔ ∃ p : GraphWalk G x y, p.weight ≤ r := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_walk_weight_eq_distance G hc x y
    exact ⟨p, hp ▸ h⟩
  · rintro ⟨p, hp⟩
    exact (weightedDistance_le_walk G hc p).trans hp

/-- The usual simple graph on the same vertices, with exactly the same edges. -/
def asSimpleGraph (G : FiniteWeightedGraph) : SimpleGraph G.V where
  Adj := G.adj
  symm := ⟨fun _ _ h => G.symm h⟩
  loopless := ⟨G.irrefl⟩

def GraphWalk.toSimple {G : FiniteWeightedGraph} :
    {x y : G.V} → GraphWalk G x y → (asSimpleGraph G).Walk x y
  | _, _, .nil _ => .nil
  | _, _, .cons h p => .cons h p.toSimple

def GraphWalk.fromSimple {G : FiniteWeightedGraph} :
    {x y : G.V} → (asSimpleGraph G).Walk x y → GraphWalk G x y
  | x, _, .nil => .nil x
  | _, _, .cons h p => .cons h (GraphWalk.fromSimple p)

theorem GraphWalk.toSimple_length {G : FiniteWeightedGraph} {x y : G.V}
    (p : GraphWalk G x y) : p.toSimple.length = p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => simpa [SimpleGraph.Walk.length, GraphWalk.length, GraphWalk.toSimple] using congrArg Nat.succ ih

theorem GraphWalk.fromSimple_length {G : FiniteWeightedGraph} {x y : G.V}
    (p : (asSimpleGraph G).Walk x y) : (GraphWalk.fromSimple p).length = p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => simpa [SimpleGraph.Walk.length, GraphWalk.length, GraphWalk.fromSimple] using congrArg Nat.succ ih

theorem asSimpleGraph_connected (G : FiniteWeightedGraph) (hc : Connected G) :
    (asSimpleGraph G).Connected := by
  letI : Nonempty G.V := ⟨G.decode ⟨0, G.order_pos⟩⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨p⟩ := hc x y
  exact ⟨p.toSimple⟩

/-- Uniform vertex delay multiplies the ordinary shortest-path distance. -/
theorem weightedDistance_uniform (G : FiniteWeightedGraph) (hc : Connected G)
    (w : ℕ) (hw : ∀ v, G.weight v = w) (x y : G.V) :
    weightedDistance G hc x y = w * (asSimpleGraph G).dist x y := by
  apply Nat.le_antisymm
  · obtain ⟨p, hp⟩ := (asSimpleGraph_connected G hc).exists_walk_length_eq_dist x y
    have h := weightedDistance_le_walk G hc (GraphWalk.fromSimple p)
    rw [GraphWalk.weight_uniform w hw, GraphWalk.fromSimple_length, hp] at h
    exact h
  · obtain ⟨p, hp⟩ := exists_walk_weight_eq_distance G hc x y
    have hlen : (asSimpleGraph G).dist x y ≤ p.length := by
      simpa [GraphWalk.toSimple_length] using SimpleGraph.dist_le p.toSimple
    have h := Nat.mul_le_mul_left w hlen
    rw [← GraphWalk.weight_uniform w hw p, hp] at h
    exact h

/-- Equation (2) of the PDF, with actual minimum distances and integer division. -/
theorem uniform_weighted_ball (G : FiniteWeightedGraph) (hc : Connected G)
    (w : ℕ) (hw : ∀ v, G.weight v = w) (hwpos : 0 < w) (x y : G.V) (r : ℕ) :
    weightedDistance G hc x y ≤ r ↔ (asSimpleGraph G).dist x y ≤ r / w := by
  rw [weightedDistance_uniform G hc w hw, Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le hwpos).symm

theorem coversIn_iff_weighted_balls (G : FiniteWeightedGraph) (hc : Connected G)
    (B : ℕ) : CoversIn G B ↔
    ∃ sources : Fin B → G.V, ∀ y, ∃ i : Fin B,
      weightedDistance G hc (sources i) y ≤ B - 1 - i.val := by
  simp only [CoversIn, weightedDistance_le_iff]

/-- The integer used in the core project is exactly the real ceiling square root. -/
theorem ceilSqrt_eq_real_ceiling (n : ℕ) : ceilSqrt n = ⌈Real.sqrt (n : ℝ)⌉₊ := by
  apply Nat.le_antisymm
  · apply (ceilSqrt_le_iff _ _).mpr
    have h := Nat.le_ceil (Real.sqrt (n : ℝ))
    have hs := Real.sqrt_nonneg (n : ℝ)
    have he := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    have hh : (n : ℝ) ≤ (⌈Real.sqrt (n : ℝ)⌉₊ : ℝ) * ⌈Real.sqrt (n : ℝ)⌉₊ := by
      nlinarith
    exact_mod_cast hh
  · apply Nat.ceil_le.mpr
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · have h := le_ceilSqrt_square n
      have hh : (n : ℝ) ≤ (ceilSqrt n : ℝ) * (ceilSqrt n : ℝ) := by exact_mod_cast h
      simpa [pow_two] using hh

end VertexWeightedBurning.Formal
