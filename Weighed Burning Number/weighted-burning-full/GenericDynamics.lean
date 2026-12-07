import Distances

/-! The legal activation characterization for every finite positive-weighted graph. -/
namespace VertexWeightedBurning.Formal.Generic

inductive ActiveBy (G : FiniteWeightedGraph) {B : ℕ}
    (sources : Fin B → G.V) (allowed : Fin B → Prop) : ℕ → G.V → Prop
  | ignite (i : Fin B) (hi : allowed i) : ActiveBy G sources allowed (i.val + 1) (sources i)
  | persist {t : ℕ} {x : G.V} :
      ActiveBy G sources allowed t x → ActiveBy G sources allowed (t + 1) x
  | transmit {t : ℕ} {x y : G.V} :
      ActiveBy G sources allowed t x → G.adj x y →
      ActiveBy G sources allowed (t + G.weight x) y

def LegalCalendar (G : FiniteWeightedGraph) {B : ℕ}
    (sources : Fin B → G.V) (allowed : Fin B → Prop) : Prop :=
  ∀ i, allowed i → ¬ ActiveBy G sources allowed i.val (sources i)

def CompletesIn (G : FiniteWeightedGraph) (B : ℕ) : Prop :=
  ∃ sources : Fin B → G.V, ∃ allowed : Fin B → Prop,
    LegalCalendar G sources allowed ∧ ∀ y, ActiveBy G sources allowed B y

def appendWalk {G : FiniteWeightedGraph} :
    {x y z : G.V} → GraphWalk G x y → GraphWalk G y z → GraphWalk G x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h p, q => .cons h (appendWalk p q)

theorem appendWalk_weight {G : FiniteWeightedGraph} {x y z : G.V}
    (p : GraphWalk G x y) (q : GraphWalk G y z) :
    (appendWalk p q).weight = p.weight + q.weight := by
  induction p with
  | nil => simp [appendWalk, GraphWalk.weight]
  | cons h p ih => simp [appendWalk, GraphWalk.weight, ih, Nat.add_assoc]

namespace ActiveBy

theorem mono {G : FiniteWeightedGraph} {B : ℕ} {sources : Fin B → G.V}
    {allowed : Fin B → Prop} {t u : ℕ} {x : G.V}
    (h : ActiveBy G sources allowed t x) (htu : t ≤ u) :
    ActiveBy G sources allowed u x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htu
  clear htu
  induction d with
  | zero => simpa using h
  | succ d ih => exact .persist ih

theorem enlarge_calendar {G : FiniteWeightedGraph} {B : ℕ}
    {sources : Fin B → G.V} {allowed allowed' : Fin B → Prop}
    (hsub : ∀ i, allowed i → allowed' i) {t : ℕ} {x : G.V}
    (h : ActiveBy G sources allowed t x) : ActiveBy G sources allowed' t x := by
  induction h with
  | ignite i hi => exact .ignite i (hsub i hi)
  | persist h ih => exact .persist ih
  | transmit h hadj ih => exact .transmit ih hadj

theorem along_walk {G : FiniteWeightedGraph} {B : ℕ}
    {sources : Fin B → G.V} {allowed : Fin B → Prop}
    {x y : G.V} (p : GraphWalk G x y) {t : ℕ}
    (h : ActiveBy G sources allowed t x) :
    ActiveBy G sources allowed (t + p.weight) y := by
  induction p generalizing t with
  | nil => simpa [GraphWalk.weight] using h
  | cons hadj p ih =>
    have hnext := ih (.transmit h hadj)
    simpa only [GraphWalk.weight, Nat.add_assoc] using hnext

theorem has_origin {G : FiniteWeightedGraph} {B : ℕ}
    {sources : Fin B → G.V} {allowed : Fin B → Prop} {t : ℕ} {y : G.V}
    (h : ActiveBy G sources allowed t y) :
    ∃ i : Fin B, i.val < t ∧
      ∃ p : GraphWalk G (sources i) y, p.weight ≤ t - 1 - i.val := by
  induction h with
  | ignite i hi => exact ⟨i, by omega, .nil _, by simp [GraphWalk.weight]⟩
  | persist h ih =>
    obtain ⟨i, hit, p, hp⟩ := ih
    exact ⟨i, by omega, p, by omega⟩
  | @transmit t x y h hadj ih =>
    obtain ⟨i, hit, p, hp⟩ := ih
    have hwx := G.weight_pos x
    refine ⟨i, by omega, appendWalk p (.cons hadj (.nil y)), ?_⟩
    rw [appendWalk_weight]
    simp only [GraphWalk.weight, Nat.add_zero]
    omega

end ActiveBy

def keptCalendar (G : FiniteWeightedGraph) {B : ℕ}
    (sources : Fin B → G.V) (i : Fin B) : Prop :=
  ¬ ActiveBy G sources (fun _ => True) i.val (sources i)

theorem skip_active_sources (G : FiniteWeightedGraph) {B : ℕ}
    (sources : Fin B → G.V) :
    ∀ t y, ActiveBy G sources (fun _ => True) t y →
      ActiveBy G sources (keptCalendar G sources) t y := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro y ha
    cases ha with
    | ignite i hi =>
      by_cases hprev : ActiveBy G sources (fun _ => True) i.val (sources i)
      · exact (ih i.val (by omega) (sources i) hprev).mono (by omega)
      · exact .ignite i hprev
    | persist h => exact .persist (ih _ (by omega) _ h)
    | @transmit t x y h hadj =>
      have hwx := G.weight_pos x
      exact .transmit (ih t (by omega) x h) hadj

theorem keptCalendar_legal (G : FiniteWeightedGraph) {B : ℕ}
    (sources : Fin B → G.V) : LegalCalendar G sources (keptCalendar G sources) := by
  intro i hi hactive
  exact hi (hactive.enlarge_calendar (fun _ _ => True.intro))

/-- The weighted-ball covering lemma, proved for all finite positive-weighted
simple graphs from the explicit legal ignition and transmission rules. -/
theorem covers_iff_legal_completion (G : FiniteWeightedGraph) (B : ℕ) :
    CoversIn G B ↔ CompletesIn G B := by
  constructor
  · rintro ⟨sources, hcover⟩
    refine ⟨sources, keptCalendar G sources, keptCalendar_legal G sources, ?_⟩
    intro y
    obtain ⟨i, p, hp⟩ := hcover y
    have hi := i.isLt
    have hstart : ActiveBy G sources (fun _ => True) (i.val + 1) (sources i) :=
      .ignite i True.intro
    have hwalk := hstart.along_walk p
    have htime : i.val + 1 + p.weight ≤ B := by omega
    exact skip_active_sources G sources B y (hwalk.mono htime)
  · rintro ⟨sources, allowed, hlegal, hactive⟩
    refine ⟨sources, ?_⟩
    intro y
    obtain ⟨i, hi, p, hp⟩ := (hactive y).has_origin
    exact ⟨i, p, hp⟩

theorem burningNumber_le_iff_legal (G : FiniteWeightedGraph) (B : ℕ) :
    burningNumber G ≤ B ↔ CompletesIn G B :=
  (burningNumber_le_iff G B).trans (covers_iff_legal_completion G B)

/-- Equation (1), with minimum weighted distances, zero-based source labels,
and a legal schedule rather than an unrestricted cover. -/
theorem completion_iff_distance_balls (G : FiniteWeightedGraph) (hc : Connected G)
    (B : ℕ) : CompletesIn G B ↔
    ∃ sources : Fin B → G.V, ∀ y, ∃ i : Fin B,
      weightedDistance G hc (sources i) y ≤ B - 1 - i.val :=
  (covers_iff_legal_completion G B).symm.trans (coversIn_iff_weighted_balls G hc B)

/-- The universal source conjecture with its original legal-process meaning. -/
def PhysicalConjecture3_3 : Prop :=
  ∀ G : FiniteWeightedGraph, Connected G →
    CompletesIn G (ceilSqrt (G.order * G.maxWeight))

theorem physical_conjecture_false : ¬ PhysicalConjecture3_3 := by
  intro hconj
  apply conjecture3_3_false
  intro G hc
  exact (burningNumber_le_iff_legal G _).mpr (hconj G hc)

theorem t4_legal_minimum (B : ℕ) : CompletesIn T4 B ↔ 11 ≤ B := by
  rw [← burningNumber_le_iff_legal, t4_burningNumber_eq_eleven]

end VertexWeightedBurning.Formal.Generic
