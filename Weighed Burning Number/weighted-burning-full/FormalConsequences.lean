import Counterexample
import DynamicSemantics
import Init.Data.Nat.Sqrt.Lemmas

/-!
# Formal consequences in the covering characterization

This file defines a finite positively vertex-weighted simple graph, its covering
burning number as an actual minimum, and integer ceiling square root. It refutes
the universal bound in this model. DynamicSemantics supplies the equivalence
with explicit legal delayed-activation calendars for the counterexample family;
this file links their least round count to the actual minimum defined here.
Real asymptotic corollaries are outside this file's scope.
-/

namespace VertexWeightedBurning.Formal

/-- Integer ceiling square root, characterized below by its square upper bound. -/
def ceilSqrt (n : Nat) : Nat :=
  if n ≤ Nat.sqrt n * Nat.sqrt n then Nat.sqrt n else Nat.sqrt n + 1

theorem le_ceilSqrt_square (n : Nat) : n ≤ ceilSqrt n * ceilSqrt n := by
  unfold ceilSqrt
  split
  · assumption
  · exact Nat.le_of_lt (Nat.lt_succ_sqrt n)

theorem ceilSqrt_le_iff (n b : Nat) : ceilSqrt n ≤ b ↔ n ≤ b * b := by
  constructor
  · intro h
    exact Nat.le_trans (le_ceilSqrt_square n) (Nat.mul_le_mul h h)
  · intro h
    unfold ceilSqrt
    split
    · exact Nat.mul_self_le_mul_self_iff.mp (Nat.le_trans (Nat.sqrt_le n) h)
    · rename_i hnot
      by_cases hgood : Nat.sqrt n + 1 ≤ b
      · exact hgood
      · have hb : b ≤ Nat.sqrt n := by omega
        have hs : b * b ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hb hb
        exact False.elim (hnot (Nat.le_trans h hs))

theorem ceilSqrt_square (b : Nat) : ceilSqrt (b * b) = b := by
  apply Nat.le_antisymm
  · exact (ceilSqrt_le_iff _ _).mpr (Nat.le_refl _)
  · exact Nat.mul_self_le_mul_self_iff.mp (le_ceilSqrt_square (b * b))

theorem ceilSqrt_mono {a b : Nat} (h : a ≤ b) : ceilSqrt a ≤ ceilSqrt b :=
  (ceilSqrt_le_iff _ _).mpr (Nat.le_trans h (le_ceilSqrt_square b))

/-- Every inhabited predicate on natural numbers has a least witness. -/
theorem exists_least (P : Nat → Prop) (hex : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k, P k → n ≤ k := by
  classical
  suffices hs : ∀ n, P n → ∃ j, P j ∧ ∀ k, P k → j ≤ k by
    rcases hex with ⟨n, hn⟩
    exact hs n hn
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hsmall : ∃ k, k < n ∧ P k
    · rcases hsmall with ⟨k, hkn, hk⟩
      exact ih k hkn hk
    · refine ⟨n, hn, ?_⟩
      intro k hk
      by_cases hgood : n ≤ k
      · exact hgood
      · exact False.elim (hsmall ⟨k, by omega, hk⟩)

noncomputable def leastWitness (P : Nat → Prop) (hex : ∃ n, P n) : Nat :=
  Classical.choose (exists_least P hex)

theorem leastWitness_spec (P : Nat → Prop) (hex : ∃ n, P n) :
    P (leastWitness P hex) ∧ ∀ k, P k → leastWitness P hex ≤ k :=
  Classical.choose_spec (exists_least P hex)

/-- A nonempty finite simple graph with positive integral vertex weights.
The two inverse maps certify that its order is exactly `order`; the maximum
weight is bounded above at every vertex and attained at some vertex. -/
structure FiniteWeightedGraph where
  V : Type
  order : Nat
  order_pos : 0 < order
  encode : V → Fin order
  decode : Fin order → V
  decode_encode : ∀ x, decode (encode x) = x
  encode_decode : ∀ i, encode (decode i) = i
  adj : V → V → Prop
  irrefl : ∀ x, ¬ adj x x
  symm : ∀ {x y}, adj x y → adj y x
  weight : V → Nat
  weight_pos : ∀ x, 0 < weight x
  maxWeight : Nat
  weight_le_max : ∀ x, weight x ≤ maxWeight
  max_attained : ∃ x, weight x = maxWeight

inductive GraphWalk (G : FiniteWeightedGraph) : G.V → G.V → Type where
  | nil (x : G.V) : GraphWalk G x x
  | cons {x y z : G.V} (h : G.adj x y) (p : GraphWalk G y z) : GraphWalk G x z

def GraphWalk.weight {G : FiniteWeightedGraph} :
    {x y : G.V} → GraphWalk G x y → Nat
  | _, _, .nil _ => 0
  | x, _, .cons _ p => G.weight x + p.weight

def Connected (G : FiniteWeightedGraph) : Prop :=
  ∀ x y : G.V, Nonempty (GraphWalk G x y)

/-- The covering characterization, with round 0 having radius B-1. -/
def CoversIn (G : FiniteWeightedGraph) (B : Nat) : Prop :=
  ∃ sources : Fin B → G.V,
    ∀ y : G.V, ∃ t : Fin B, ∃ p : GraphWalk G (sources t) y,
      p.weight ≤ B - 1 - t.val

theorem coversIn_mono (G : FiniteWeightedGraph) {B B' : Nat} (hB : B ≤ B')
    (hcover : CoversIn G B) : CoversIn G B' := by
  rcases hcover with ⟨sources, hcov⟩
  let base : G.V := G.decode ⟨0, G.order_pos⟩
  refine ⟨fun t => if h : t.val < B then sources ⟨t.val, h⟩ else base, ?_⟩
  intro y
  rcases hcov y with ⟨⟨t, ht⟩, p, hp⟩
  refine ⟨⟨t, by omega⟩, ?_⟩
  dsimp only
  rw [dite_eq_left ht]
  refine ⟨p, ?_⟩
  change p.weight ≤ B - 1 - t at hp
  change p.weight ≤ B' - 1 - t
  omega

theorem coversIn_order (G : FiniteWeightedGraph) : CoversIn G G.order := by
  refine ⟨G.decode, ?_⟩
  intro y
  refine ⟨G.encode y, ?_⟩
  rw [G.decode_encode y]
  exact ⟨.nil y, Nat.zero_le _⟩

noncomputable def burningNumber (G : FiniteWeightedGraph) : Nat :=
  leastWitness (CoversIn G) ⟨G.order, coversIn_order G⟩

theorem burningNumber_cover (G : FiniteWeightedGraph) : CoversIn G (burningNumber G) :=
  (leastWitness_spec (CoversIn G) ⟨G.order, coversIn_order G⟩).1

theorem burningNumber_le_iff (G : FiniteWeightedGraph) (B : Nat) :
    burningNumber G ≤ B ↔ CoversIn G B := by
  constructor
  · intro h
    exact coversIn_mono G h (burningNumber_cover G)
  · exact (leastWitness_spec (CoversIn G) ⟨G.order, coversIn_order G⟩).2 B

theorem burningNumber_pos (G : FiniteWeightedGraph) : 0 < burningNumber G := by
  rcases burningNumber_cover G with ⟨sources, hcov⟩
  rcases hcov (G.decode ⟨0, G.order_pos⟩) with ⟨t, _⟩
  have := t.isLt
  omega

/-- The finite graph T_m, now as an instance of the universal graph model. -/
abbrev treeGraph (m w : Nat) (hm : 0 < m) (hw : 0 < w) : FiniteWeightedGraph where
  V := Vertex m
  order := 5 * m
  order_pos := by omega
  encode := VertexWeightedBurning.toFin
  decode := VertexWeightedBurning.fromFin
  decode_encode := VertexWeightedBurning.fromFin_toFin
  encode_decode := VertexWeightedBurning.toFin_fromFin
  adj := VertexWeightedBurning.adj m
  irrefl := VertexWeightedBurning.adj_irrefl
  symm := VertexWeightedBurning.adj_symm
  weight := fun _ => w
  weight_pos := fun _ => hw
  maxWeight := w
  weight_le_max := fun _ => Nat.le_refl _
  max_attained := ⟨(⟨0, hm⟩, .c), rfl⟩

def walkToCore {m w : Nat} {hm : 0 < m} {hw : 0 < w} :
    {x y : Vertex m} → GraphWalk (treeGraph m w hm hw) x y → Walk m x y
  | _, _, .nil x => .nil x
  | _, _, .cons h p => .cons h (walkToCore p)

def walkFromCore {m w : Nat} {hm : 0 < m} {hw : 0 < w} :
    {x y : Vertex m} → Walk m x y → GraphWalk (treeGraph m w hm hw) x y
  | _, _, .nil x => @GraphWalk.nil (treeGraph m w hm hw) x
  | _, _, .cons h p => @GraphWalk.cons (treeGraph m w hm hw) _ _ _ h (walkFromCore p)

theorem walkToCore_weight {m w : Nat} {hm : 0 < m} {hw : 0 < w} :
    ∀ {x y : Vertex m} (p : GraphWalk (treeGraph m w hm hw) x y),
      (walkToCore p).weight (fun _ => w) = p.weight
  | _, _, .nil _ => rfl
  | _, _, .cons _ p => by
    change w + (walkToCore p).weight (fun _ => w) = w + p.weight
    rw [walkToCore_weight p]

theorem walkFromCore_weight {m w : Nat} {hm : 0 < m} {hw : 0 < w} :
    ∀ {x y : Vertex m} (p : Walk m x y),
      (walkFromCore (hm := hm) (hw := hw) p).weight = p.weight (fun _ => w)
  | _, _, .nil _ => rfl
  | _, _, .cons _ p => by
    change w + (walkFromCore (hm := hm) (hw := hw) p).weight = w + p.weight (fun _ => w)
    rw [walkFromCore_weight p]

theorem treeGraph_connected (m w : Nat) (hm : 0 < m) (hw : 0 < w) :
    Connected (treeGraph m w hm hw) := by
  intro x y
  rcases t_connected hm x y with ⟨p⟩
  exact ⟨walkFromCore p⟩

theorem treeGraph_covers_iff (m w B : Nat) (hm : 0 < m) (hw : 0 < w) :
    CoversIn (treeGraph m w hm hw) B ↔ BurnableIn m (fun _ => w) B := by
  constructor
  · rintro ⟨sources, hcov⟩
    refine ⟨sources, ?_⟩
    intro y
    rcases hcov y with ⟨t, p, hp⟩
    exact ⟨t, walkToCore p, by rw [walkToCore_weight]; exact hp⟩
  · rintro ⟨sources, hcov⟩
    refine ⟨sources, ?_⟩
    intro y
    rcases hcov y with ⟨t, p, hp⟩
    exact ⟨t, walkFromCore p, by rw [walkFromCore_weight]; exact hp⟩

/-- For every positive uniform T_m, the covering minimum is also the least
round bound for a legal delayed-activation calendar. -/
theorem treeGraph_burningNumber_le_iff_legal (m w B : Nat) (hm : 0 < m) (hw : 0 < w) :
    burningNumber (treeGraph m w hm hw) ≤ B ↔
      ∃ sources : Fin B → Vertex m, ∃ allowed : Fin B → Prop,
        LegalCalendar (fun _ => w) sources allowed ∧
          ∀ y, ActiveBy (fun _ => w) sources allowed B y :=
  (burningNumber_le_iff _ B).trans
    ((treeGraph_covers_iff m w B hm hw).trans
      (burnable_iff_legal_activation (fun _ => w) (by intro; omega)))

/-- The conjectured universal bound, expressed through the covering model. -/
def Conjecture3_3 : Prop :=
  ∀ G : FiniteWeightedGraph, Connected G →
    burningNumber G ≤ ceilSqrt (G.order * G.maxWeight)

abbrev T4 := treeGraph 4 5 (by decide) (by decide)

theorem t4_burningNumber_eq_eleven : burningNumber T4 = 11 := by
  apply Nat.le_antisymm
  · exact (burningNumber_le_iff _ _).mpr
      ((treeGraph_covers_iff 4 5 11 (by decide) (by decide)).mpr t4_burnable_eleven)
  · by_cases hgood : 11 ≤ burningNumber T4
    · exact hgood
    · apply False.elim
      have hle : burningNumber T4 ≤ 10 := by omega
      have hcover := (burningNumber_le_iff T4 10).mp hle
      have hcore := (treeGraph_covers_iff 4 5 10 (by decide) (by decide)).mp hcover
      exact t4_refutes_conjecture.2 10 (Nat.le_refl _) hcore

theorem ceilSqrt_one_hundred : ceilSqrt 100 = 10 :=
  ceilSqrt_square 10

/-- The legal process on T4 can finish by round B exactly when B>=11. -/
theorem t4_legal_iff_eleven_le (B : Nat) :
    (∃ sources : Fin B → Vertex 4, ∃ allowed : Fin B → Prop,
      LegalCalendar (fun _ => 5) sources allowed ∧
        ∀ y, ActiveBy (fun _ => 5) sources allowed B y) ↔ 11 ≤ B := by
  rw [← treeGraph_burningNumber_le_iff_legal 4 5 B (by decide) (by decide)]
  exact Iff.of_eq (congrArg (fun b => b ≤ B) t4_burningNumber_eq_eleven)

/-- A closed refutation of the universal finite-graph covering conjecture. -/
theorem conjecture3_3_false : ¬ Conjecture3_3 := by
  intro hconj
  have h := hconj T4 (treeGraph_connected 4 5 (by decide) (by decide))
  change burningNumber T4 ≤ ceilSqrt 100 at h
  rw [t4_burningNumber_eq_eleven, ceilSqrt_one_hundred] at h
  omega

/-- The general lower bound as an inequality for an actual minimum. -/
theorem treeGraph_burning_lower_bound (m w : Nat) (hm : 0 < m) (hw : 0 < w)
    (h : 3 * w < 4 * m) : 2 * w + 1 ≤ burningNumber (treeGraph m w hm hw) := by
  by_cases hgood : 2 * w + 1 ≤ burningNumber (treeGraph m w hm hw)
  · exact hgood
  · apply False.elim
    have hB : burningNumber (treeGraph m w hm hw) ≤ 2 * w := by omega
    have hcover := (burningNumber_le_iff _ _).mp hB
    have hcore := (treeGraph_covers_iff m w (2 * w) hm hw).mp hcover
    exact not_burnable_two_w m w (by omega) h hcore

/-- Every member of the infinite subfamily violates the ceiling-square-root bound. -/
theorem infinite_family_ceiling_violation (k : Nat) :
    let t := k + 1
    let m := 3 * t + 1
    let w := 4 * t + 1
    let G := treeGraph m w (by omega) (by omega)
    ceilSqrt (G.order * G.maxWeight) < burningNumber G := by
  dsimp only
  have harith := (infinite_family_disproof k).1
  have hceil := (ceilSqrt_le_iff _ (8 * (k + 1) + 2)).mpr harith
  have hlower := treeGraph_burning_lower_bound (3 * (k + 1) + 1)
    (4 * (k + 1) + 1) (by omega) (by omega) (by omega)
  change ceilSqrt ((5 * (3 * (k + 1) + 1)) * (4 * (k + 1) + 1)) < _
  omega

/-- An explicit unbounded difference for the actual minimum and integer ceiling. -/
theorem unbounded_ceiling_gap (s : Nat) :
    let m := 12 * s + 31
    let w := 16 * s + 41
    let G := treeGraph m w (by omega) (by omega)
    ceilSqrt (G.order * G.maxWeight) + (s + 3) ≤ burningNumber G := by
  dsimp only
  have harith := (unbounded_additive_gap s).1
  have hceil := (ceilSqrt_le_iff _ (31 * s + 80)).mpr harith
  have hlower := treeGraph_burning_lower_bound (12 * s + 31) (16 * s + 41)
    (by omega) (by omega) (by omega)
  change ceilSqrt ((5 * (12 * s + 31)) * (16 * s + 41)) + (s + 3) ≤ _
  omega

/-- Arbitrarily large additive violations exist among connected finite graphs. -/
theorem exists_arbitrarily_large_gap (gap : Nat) :
    ∃ G : FiniteWeightedGraph, Connected G ∧
      ceilSqrt (G.order * G.maxWeight) + gap ≤ burningNumber G := by
  let G := treeGraph (12 * gap + 31) (16 * gap + 41) (by omega) (by omega)
  refine ⟨G, treeGraph_connected _ _ _ _, ?_⟩
  have h := unbounded_ceiling_gap gap
  change ceilSqrt (G.order * G.maxWeight) + (gap + 3) ≤ burningNumber G at h
  omega

/-- All numerical data of the smallest displayed counterexample. -/
theorem t4_counterexample_data :
    Connected T4 ∧ T4.order = 20 ∧ T4.maxWeight = 5 ∧
      burningNumber T4 = 11 ∧ ceilSqrt (T4.order * T4.maxWeight) = 10 :=
  ⟨treeGraph_connected 4 5 (by decide) (by decide), rfl, rfl,
    t4_burningNumber_eq_eleven, ceilSqrt_one_hundred⟩

#print axioms conjecture3_3_false
#print axioms t4_burningNumber_eq_eleven
#print axioms t4_legal_iff_eleven_le
#print axioms infinite_family_ceiling_violation
#print axioms unbounded_ceiling_gap
#print axioms exists_arbitrarily_large_gap

end VertexWeightedBurning.Formal
