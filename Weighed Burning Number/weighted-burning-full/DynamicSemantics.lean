import Counterexample

/-!
# Legal round-by-round activation and the weighted cover

Sources are assigned to rounds 1,...,B. Activation persists, and activation
of x permits transmission to an adjacent vertex after wt(x) further rounds.
The `allowed` predicate records which proposed ignitions are actually made.
A legal ignition is inactive at the START of its round, so fire arriving
concurrently in that round does not make that ignition illegal.
-/
namespace VertexWeightedBurning

inductive ActiveBy {m B : Nat} (wt : Vertex m → Nat)
    (sources : Fin B → Vertex m) (allowed : Fin B → Prop) : Nat → Vertex m → Prop
  | ignite (i : Fin B) (hi : allowed i) :
      ActiveBy wt sources allowed (i.val + 1) (sources i)
  | persist {t : Nat} {x : Vertex m} :
      ActiveBy wt sources allowed t x → ActiveBy wt sources allowed (t + 1) x
  | transmit {t : Nat} {x y : Vertex m} :
      ActiveBy wt sources allowed t x → adj m x y →
      ActiveBy wt sources allowed (t + wt x) y

def LegalCalendar {m B : Nat} (wt : Vertex m → Nat)
    (sources : Fin B → Vertex m) (allowed : Fin B → Prop) : Prop :=
  ∀ i, allowed i → ¬ ActiveBy wt sources allowed i.val (sources i)

namespace Walk

theorem weight_append {m : Nat} (wt : Vertex m → Nat)
    {x y z : Vertex m} (p : Walk m x y) (q : Walk m y z) :
    (p.append q).weight wt = p.weight wt + q.weight wt := by
  induction p with
  | nil => simp [append, weight]
  | cons h p ih =>
    simp only [append, weight, ih, Nat.add_assoc]

end Walk

namespace ActiveBy

theorem mono {m B : Nat} {wt : Vertex m → Nat}
    {sources : Fin B → Vertex m} {allowed : Fin B → Prop}
    {t u : Nat} {x : Vertex m} (h : ActiveBy wt sources allowed t x)
    (htu : t ≤ u) : ActiveBy wt sources allowed u x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htu
  clear htu
  induction d with
  | zero => simpa using h
  | succ d ih => exact .persist ih

theorem enlarge_calendar {m B : Nat} {wt : Vertex m → Nat}
    {sources : Fin B → Vertex m} {allowed allowed' : Fin B → Prop}
    (hsub : ∀ i, allowed i → allowed' i) {t : Nat} {x : Vertex m}
    (h : ActiveBy wt sources allowed t x) : ActiveBy wt sources allowed' t x := by
  induction h with
  | ignite i hi => exact .ignite i (hsub i hi)
  | persist h ih => exact .persist ih
  | transmit h hadj ih => exact .transmit ih hadj

theorem along_walk {m B : Nat} {wt : Vertex m → Nat}
    {sources : Fin B → Vertex m} {allowed : Fin B → Prop}
    {x y : Vertex m} (p : Walk m x y) {t : Nat}
    (h : ActiveBy wt sources allowed t x) :
    ActiveBy wt sources allowed (t + p.weight wt) y := by
  induction p generalizing t with
  | nil => simpa [Walk.weight] using h
  | @cons x z y hadj p ih =>
    have hnext := ih (.transmit h hadj)
    simpa only [Walk.weight, Nat.add_assoc] using hnext

/-- Every activation has an earlier source and a propagation walk with
exactly the available delay bound. This is the lower-bound direction of
Lemma 2.5, derived from the explicit activation rules. -/
theorem has_origin {m B : Nat} {wt : Vertex m → Nat}
    (hw : ∀ x, 1 ≤ wt x) {sources : Fin B → Vertex m}
    {allowed : Fin B → Prop} {t : Nat} {y : Vertex m}
    (h : ActiveBy wt sources allowed t y) :
    ∃ i : Fin B, i.val < t ∧
      ∃ p : Walk m (sources i) y, p.weight wt ≤ t - 1 - i.val := by
  induction h with
  | ignite i hi => exact ⟨i, by omega, .nil _, by simp [Walk.weight]⟩
  | @persist t y h ih =>
    obtain ⟨i, hit, p, hp⟩ := ih
    exact ⟨i, by omega, p, by omega⟩
  | @transmit t x y h hadj ih =>
    obtain ⟨i, hit, p, hp⟩ := ih
    have hwx := hw x
    refine ⟨i, by omega, p.append (.cons hadj (.nil y)), ?_⟩
    rw [Walk.weight_append]
    simp only [Walk.weight, Nat.add_zero]
    omega

end ActiveBy

/-- Drop a proposed source precisely when it was already activated before
its round in the unrestricted calendar. -/
def keptCalendar {m B : Nat} (wt : Vertex m → Nat)
    (sources : Fin B → Vertex m) (i : Fin B) : Prop :=
  ¬ ActiveBy wt sources (fun _ => True) i.val (sources i)

/-- Skipping an already-active source preserves every activation time.
Positive delays make all transmission dependencies strictly earlier. -/
theorem skip_active_sources {m B : Nat} (wt : Vertex m → Nat)
    (hw : ∀ x, 1 ≤ wt x) (sources : Fin B → Vertex m) :
    ∀ t y, ActiveBy wt sources (fun _ => True) t y →
      ActiveBy wt sources (keptCalendar wt sources) t y := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro y ha
    cases ha with
    | ignite i hi =>
      by_cases hprev : ActiveBy wt sources (fun _ => True) i.val (sources i)
      · exact (ih i.val (by omega) (sources i) hprev).mono (by omega)
      · exact .ignite i hprev
    | persist h => exact .persist (ih _ (by omega) _ h)
    | @transmit t x y h hadj =>
      have hwx := hw x
      exact .transmit (ih t (by omega) x h) hadj

theorem keptCalendar_legal {m B : Nat} (wt : Vertex m → Nat)
    (sources : Fin B → Vertex m) : LegalCalendar wt sources (keptCalendar wt sources) := by
  intro i hi hactive
  exact hi (hactive.enlarge_calendar (fun _ _ => True.intro))

/-- The paper's covering characterization is proved equivalent, for the
entire counterexample family and every positive weight assignment, to a
legal ignition calendar with explicit delayed transmission rules. -/
theorem burnable_iff_legal_activation {m B : Nat} (wt : Vertex m → Nat)
    (hw : ∀ x, 1 ≤ wt x) :
    BurnableIn m wt B ↔
      ∃ sources : Fin B → Vertex m, ∃ allowed : Fin B → Prop,
        LegalCalendar wt sources allowed ∧ ∀ y, ActiveBy wt sources allowed B y := by
  constructor
  · rintro ⟨sources, hcover⟩
    refine ⟨sources, keptCalendar wt sources, keptCalendar_legal wt sources, ?_⟩
    intro y
    obtain ⟨i, p, hp⟩ := hcover y
    have hi := i.isLt
    have hstart : ActiveBy wt sources (fun _ => True) (i.val + 1) (sources i) :=
      .ignite i True.intro
    have hwalk := hstart.along_walk p
    have htime : i.val + 1 + p.weight wt ≤ B := by omega
    exact skip_active_sources wt hw sources B y (hwalk.mono htime)
  · rintro ⟨sources, allowed, hlegal, hactive⟩
    refine ⟨sources, ?_⟩
    intro y
    obtain ⟨i, hi, p, hp⟩ := (hactive y).has_origin hw
    exact ⟨i, p, hp⟩

/-- In particular, every purported legal ten-round process on the
20-vertex, weight-five example is impossible. -/
theorem t4_no_legal_ten_round_process :
    ¬ ∃ sources : Fin 10 → Vertex 4, ∃ allowed : Fin 10 → Prop,
      LegalCalendar (fun _ => 5) sources allowed ∧
      ∀ y, ActiveBy (fun _ => 5) sources allowed 10 y := by
  intro h
  exact (t4_refutes_conjecture.2 10 (by omega))
    ((burnable_iff_legal_activation (fun _ : Vertex 4 => 5) (by intro; omega)).mpr h)

theorem t4_legal_eleven_round_process :
    ∃ sources : Fin 11 → Vertex 4, ∃ allowed : Fin 11 → Prop,
      LegalCalendar (fun _ => 5) sources allowed ∧
      ∀ y, ActiveBy (fun _ => 5) sources allowed 11 y :=
  (burnable_iff_legal_activation (fun _ : Vertex 4 => 5) (by intro; omega)).mp
    t4_burnable_eleven

end VertexWeightedBurning
