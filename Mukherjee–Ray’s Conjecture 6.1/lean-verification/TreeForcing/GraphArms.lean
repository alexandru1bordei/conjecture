import TreeForcing.GraphSemantics
import TreeForcing.ArmModel

namespace TreeForcing
namespace ArmModel

variable {p : ℕ} (M : ArmModel p)

/-- Actual graph vertices: core vertices and individual arm vertices. -/
def Vertex := Fin M.coreSize ⊕ (Σ i : Fin p, Fin (M.length i))

instance vertexFintype : Fintype M.Vertex := by
  unfold Vertex
  infer_instance

instance vertexDecidableEq : DecidableEq M.Vertex := by
  unfold Vertex
  infer_instance

def armAdj (H : SimpleGraph (Fin M.coreSize)) : M.Vertex → M.Vertex → Prop
  | .inl u, .inl v => H.Adj u v
  | .inl u, .inr ⟨i, k⟩ => u = M.attach i ∧ k.val = 0
  | .inr ⟨i, k⟩, .inl u => u = M.attach i ∧ k.val = 0
  | .inr ⟨i, k⟩, .inr ⟨j, l⟩ =>
      i = j ∧ (k.val + 1 = l.val ∨ l.val + 1 = k.val)

def armGraph (H : SimpleGraph (Fin M.coreSize)) : SimpleGraph M.Vertex where
  Adj := M.armAdj H
  symm := ⟨by
    intro u v h
    cases u with
    | inl u =>
        cases v with
        | inl v => exact h.symm
        | inr v => exact h
    | inr u =>
        cases v with
        | inl v => exact h
        | inr v => exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro u
    cases u with
    | inl u => exact H.loopless.irrefl u
    | inr u =>
        intro h
        rcases h.2 with h | h <;> omega⟩

def prefixSet (s : Fin p → ℕ) : Set M.Vertex :=
  {v | match v with
  | .inl _ => True
  | .inr ⟨i, k⟩ => k.val < s i}

@[simp] theorem core_mem_prefixSet (s : Fin p → ℕ) (u : Fin M.coreSize) :
    Sum.inl u ∈ M.prefixSet s := trivial

@[simp] theorem arm_mem_prefixSet (s : Fin p → ℕ) (i : Fin p)
    (k : Fin (M.length i)) :
    Sum.inr ⟨i, k⟩ ∈ M.prefixSet s ↔ k.val < s i := Iff.rfl

/-- Once the core and the start of an arm are colored, the whole arm colors. -/
theorem black_arm_of_first (H : SimpleGraph (Fin M.coreSize))
    (S : Set M.Vertex)
    (hcore : ∀ u : Fin M.coreSize, Black (M.armGraph H) S (.inl u))
    (i : Fin p)
    (hfirst : Black (M.armGraph H) S
      (.inr ⟨i, ⟨0, M.length_pos i⟩⟩)) :
    ∀ k : Fin (M.length i), Black (M.armGraph H) S (.inr ⟨i, k⟩) := by
  have h : ∀ n : ℕ, ∀ k : Fin (M.length i), k.val = n →
      Black (M.armGraph H) S (.inr ⟨i, k⟩) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro k hk
        by_cases hn : n = 0
        · have heq : k = ⟨0, M.length_pos i⟩ := by
            apply Fin.ext
            change k.val = 0
            omega
          simpa [heq] using hfirst
        · let prev : Fin (M.length i) := ⟨n - 1, by omega⟩
          have hp : prev.val + 1 = k.val := by dsimp [prev]; omega
          have hb : Black (M.armGraph H) S (.inr ⟨i, prev⟩) :=
            ih prev.val (by dsimp [prev]; omega) prev rfl
          apply Black.force hb
          · exact ⟨rfl, Or.inl hp⟩
          · intro w huw hwk
            cases w with
            | inl u => exact hcore u
            | inr w =>
                rcases w with ⟨j, l⟩
                change i = j ∧ (prev.val + 1 = l.val ∨ l.val + 1 = prev.val) at huw
                rcases huw with ⟨hij, hforward | hbackward⟩
                · subst j
                  have hlk : l = k := Fin.ext (by omega)
                  subst l
                  exact False.elim (hwk rfl)
                · subst j
                  exact ih l.val (by dsimp [prev] at hbackward; omega) l rfl
  intro k
  exact h k.val k rfl

/-- The forward forcing implication of the arm-prefix description. -/
theorem prefixSet_isZeroForcing (H : SimpleGraph (Fin M.coreSize))
    (s : Fin p → ℕ) (hs : M.PrefixAdmissible s) :
    IsZeroForcing (M.armGraph H) (M.prefixSet s) := by
  have hcore : ∀ u : Fin M.coreSize,
      Black (M.armGraph H) (M.prefixSet s) (.inl u) :=
    fun u => .initial trivial
  have hpositive : ∀ i : Fin p, 0 < s i → ∀ k : Fin (M.length i),
      Black (M.armGraph H) (M.prefixSet s) (.inr ⟨i, k⟩) := by
    intro i hi
    apply M.black_arm_of_first H (M.prefixSet s) hcore i
    exact .initial hi
  have hfirst : ∀ i : Fin p,
      Black (M.armGraph H) (M.prefixSet s)
        (.inr ⟨i, ⟨0, M.length_pos i⟩⟩) := by
    intro i
    by_cases hi : 0 < s i
    · exact hpositive i hi _
    · have hsi : s i = 0 := by omega
      apply Black.force (hcore (M.attach i))
      · exact ⟨rfl, rfl⟩
      · intro w huw hwi
        cases w with
        | inl u => exact hcore u
        | inr w =>
            rcases w with ⟨j, k⟩
            change M.attach i = M.attach j ∧ k.val = 0 at huw
            by_cases hj : 0 < s j
            · exact hpositive j hj k
            · have hsj : s j = 0 := by omega
              have hij : i = j := hs.2 i j huw.1 hsi hsj
              subst j
              have hk : k = ⟨0, M.length_pos i⟩ := Fin.ext huw.2
              subst k
              exact False.elim (hwi rfl)
  intro v
  cases v with
  | inl u => exact hcore u
  | inr v =>
      rcases v with ⟨i, k⟩
      exact M.black_arm_of_first H (M.prefixSet s) hcore i (hfirst i) k

def armPair (i j : Fin p) : Set M.Vertex :=
  {v | match v with
  | .inl _ => False
  | .inr ⟨a, _⟩ => a = i ∨ a = j}

/-- Two complete arms at one attachment form a fort. -/
theorem armPair_isFort (H : SimpleGraph (Fin M.coreSize))
    {i j : Fin p} (hij : i ≠ j) (hattach : M.attach i = M.attach j) :
    IsFort (M.armGraph H) (M.armPair i j) := by
  intro u hu v huv hv
  cases u with
  | inl u =>
      cases v with
      | inl v => exact False.elim hv
      | inr v =>
          rcases v with ⟨a, k⟩
          change u = M.attach a ∧ k.val = 0 at huv
          change a = i ∨ a = j at hv
          rcases hv with rfl | rfl
          · refine ⟨.inr ⟨j, ⟨0, M.length_pos j⟩⟩, ?_, Or.inr rfl, ?_⟩
            · exact ⟨huv.1.trans hattach, rfl⟩
            · intro heq
              exact hij (congrArg Sigma.fst (Sum.inr.inj heq)).symm
          · refine ⟨.inr ⟨i, ⟨0, M.length_pos i⟩⟩, ?_, Or.inl rfl, ?_⟩
            · exact ⟨huv.1.trans hattach.symm, rfl⟩
            · intro heq
              exact hij (congrArg Sigma.fst (Sum.inr.inj heq))
  | inr u =>
      rcases u with ⟨a, k⟩
      cases v with
      | inl v => exact False.elim hv
      | inr v =>
          rcases v with ⟨b, l⟩
          change a = b ∧ _ at huv
          obtain ⟨rfl, _⟩ := huv
          exact False.elim (hu hv)

/-- Reverse forcing implication on actual prefix vertex sets. -/
theorem prefixSet_admissible_of_isZeroForcing (H : SimpleGraph (Fin M.coreSize))
    (s : Fin p → ℕ) (hs : ∀ i, s i ≤ M.length i)
    (hz : IsZeroForcing (M.armGraph H) (M.prefixSet s)) :
    M.PrefixAdmissible s := by
  refine ⟨hs, ?_⟩
  intro i j hattach hi hj
  by_contra hij
  have hne : (M.armPair i j).Nonempty :=
    ⟨.inr ⟨i, ⟨0, M.length_pos i⟩⟩, Or.inl rfl⟩
  apply hz.meets_fort (M.armPair_isFort H hij hattach) hne
  apply Set.disjoint_left.mpr
  intro v hvS hvF
  cases v with
  | inl v => exact hvF
  | inr v =>
      rcases v with ⟨a, k⟩
      change k.val < s a at hvS
      change a = i ∨ a = j at hvF
      rcases hvF with rfl | rfl <;> omega

theorem prefixSet_isZeroForcing_iff (H : SimpleGraph (Fin M.coreSize))
    (s : Fin p → ℕ) (hs : ∀ i, s i ≤ M.length i) :
    IsZeroForcing (M.armGraph H) (M.prefixSet s) ↔ M.PrefixAdmissible s :=
  ⟨M.prefixSet_admissible_of_isZeroForcing H s hs,
    M.prefixSet_isZeroForcing H s⟩

/-- Prefix vertex sets are genuinely induced-connected when the core is connected. -/
theorem prefixSet_connected (H : SimpleGraph (Fin M.coreSize))
    (hH : H.Connected) (s : Fin p → ℕ) :
    ((M.armGraph H).induce (M.prefixSet s)).Connected := by
  let K := (M.armGraph H).induce (M.prefixSet s)
  let coreHom : H →g K :=
    { toFun := fun u => ⟨.inl u, trivial⟩
      map_rel' := fun h => h }
  have hcc (u v : Fin M.coreSize) :
      K.Reachable ⟨.inl u, trivial⟩ ⟨.inl v, trivial⟩ :=
    (hH u v).map coreHom
  have harm : ∀ n : ℕ, ∀ (i : Fin p) (k : Fin (M.length i))
      (hk : k.val < s i), k.val = n →
      K.Reachable ⟨.inl (M.attach i), trivial⟩ ⟨.inr ⟨i, k⟩, hk⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro i k hk hkn
        by_cases hn : n = 0
        · apply SimpleGraph.Adj.reachable
          exact ⟨rfl, by omega⟩
        · let prev : Fin (M.length i) := ⟨n - 1, by omega⟩
          have hp : prev.val < s i := by dsimp [prev]; omega
          have hr := ih prev.val (by dsimp [prev]; omega) i prev hp rfl
          apply hr.trans
          apply SimpleGraph.Adj.reachable
          exact ⟨rfl, Or.inl (by dsimp [prev]; omega)⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable K).mpr
  refine ⟨⟨.inl ⟨0, M.core_pos⟩, trivial⟩, ?_⟩
  intro v
  rcases v with ⟨v, hv⟩
  cases v with
  | inl u => exact hcc _ u
  | inr v =>
      rcases v with ⟨i, k⟩
      exact (hcc _ (M.attach i)).trans (harm k.val i k hv rfl)

theorem prefixSet_connectedForcing_iff (H : SimpleGraph (Fin M.coreSize))
    (hH : H.Connected) (s : Fin p → ℕ) (hs : ∀ i, s i ≤ M.length i) :
    ConnectedForcing (M.armGraph H) (M.prefixSet s) ↔ M.PrefixAdmissible s := by
  constructor
  · intro hz
    exact M.prefixSet_admissible_of_isZeroForcing H s hs hz.2
  · intro hs'
    exact ⟨M.prefixSet_connected H hH s, M.prefixSet_isZeroForcing H s hs'⟩

def armTail (i : Fin p) (k : Fin (M.length i)) : Set M.Vertex :=
  {v | match v with
  | .inl _ => False
  | .inr ⟨j, l⟩ => j = i ∧ k.val ≤ l.val}

/-- An edge can enter a terminal arm segment only at its first vertex. -/
theorem armTail_boundary (H : SimpleGraph (Fin M.coreSize))
    (i : Fin p) (k : Fin (M.length i))
    {u v : M.Vertex} (hu : u ∉ M.armTail i k) (hv : v ∈ M.armTail i k)
    (huv : (M.armGraph H).Adj u v) : v = .inr ⟨i, k⟩ := by
  cases v with
  | inl v => exact False.elim hv
  | inr v =>
      rcases v with ⟨j, l⟩
      change j = i ∧ k.val ≤ l.val at hv
      obtain ⟨rfl, hkl⟩ := hv
      cases u with
      | inl u =>
          change u = M.attach j ∧ l.val = 0 at huv
          have hlk : l = k := Fin.ext (by omega)
          subst l
          rfl
      | inr u =>
          rcases u with ⟨a, m⟩
          change a = j ∧ (m.val + 1 = l.val ∨ l.val + 1 = m.val) at huv
          obtain ⟨rfl, hadj⟩ := huv
          have hmk : m.val < k.val := by
            by_contra hmk
            exact hu ⟨rfl, by omega⟩
          have hlk : l = k := Fin.ext (by rcases hadj with h | h <;> omega)
          subst l
          rfl

/-- A connected selected vertex set containing the core contains every arm prefix. -/
theorem connectedSet_arm_downclosed (H : SimpleGraph (Fin M.coreSize))
    (S : Set M.Vertex) (hS : ((M.armGraph H).induce S).Connected)
    (hcore : ∀ u : Fin M.coreSize, Sum.inl u ∈ S)
    (i : Fin p) (k l : Fin (M.length i)) (hkl : k.val ≤ l.val)
    (hl : Sum.inr ⟨i, l⟩ ∈ S) : Sum.inr ⟨i, k⟩ ∈ S := by
  by_contra hk
  have hedge : ∀ u ∈ S, ∀ v ∈ S, (M.armGraph H).Adj u v →
      (u ∈ M.armTail i k ↔ v ∈ M.armTail i k) := by
    intro u hu v hv huv
    constructor
    · intro huF
      by_contra hvF
      have heq := M.armTail_boundary H i k hvF huF huv.symm
      exact hk (heq ▸ hu)
    · intro hvF
      by_contra huF
      have heq := M.armTail_boundary H i k huF hvF huv
      exact hk (heq ▸ hv)
  have heq := connected_induce_mem_iff hS hedge
    (hcore ⟨0, M.core_pos⟩) hl
  exact heq.mpr ⟨rfl, hkl⟩

/-- Every downward closed arm selection has a bounded prefix-length tuple. -/
theorem eq_prefixSet_of_downclosed (S : Set M.Vertex)
    (hcore : ∀ u : Fin M.coreSize, Sum.inl u ∈ S)
    (hdown : ∀ (i : Fin p) (k l : Fin (M.length i)), k.val ≤ l.val →
      Sum.inr ⟨i, l⟩ ∈ S → Sum.inr ⟨i, k⟩ ∈ S) :
    ∃ s : Fin p → ℕ, (∀ i, s i ≤ M.length i) ∧ S = M.prefixSet s := by
  classical
  let absent (i : Fin p) (m : ℕ) : Prop :=
    ¬ ∃ h : m < M.length i, Sum.inr ⟨i, (⟨m, h⟩ : Fin (M.length i))⟩ ∈ S
  have hex (i : Fin p) : ∃ m, absent i m := by
    refine ⟨M.length i, ?_⟩
    rintro ⟨h, _⟩
    omega
  let s (i : Fin p) : ℕ := Nat.find (hex i)
  have hs (i : Fin p) : s i ≤ M.length i := by
    apply Nat.find_min' (hex i)
    rintro ⟨h, _⟩
    omega
  have hmem (i : Fin p) (k : Fin (M.length i)) :
      Sum.inr ⟨i, k⟩ ∈ S ↔ k.val < s i := by
    constructor
    · intro hk
      by_contra hks
      have hsk : s i ≤ k.val := by omega
      have hsl : s i < M.length i := lt_of_le_of_lt hsk k.isLt
      have hselected := hdown i ⟨s i, hsl⟩ k hsk hk
      exact (Nat.find_spec (hex i)) ⟨hsl, hselected⟩
    · intro hk
      have hn : ¬ absent i k.val := Nat.find_min (hex i) hk
      have he : ∃ h : k.val < M.length i,
          Sum.inr ⟨i, (⟨k.val, h⟩ : Fin (M.length i))⟩ ∈ S :=
        Classical.not_not.mp hn
      obtain ⟨h, hmem⟩ := he
      exact hmem
  refine ⟨s, hs, ?_⟩
  apply Set.ext
  intro v
  cases v with
  | inl u => exact ⟨fun _ => trivial, fun _ => hcore u⟩
  | inr v =>
      rcases v with ⟨i, k⟩
      exact hmem i k

/-- Genuine induced connectivity supplies the exact prefix representation. -/
theorem connectedSet_eq_prefix (H : SimpleGraph (Fin M.coreSize))
    (S : Set M.Vertex) (hS : ((M.armGraph H).induce S).Connected)
    (hcore : ∀ u : Fin M.coreSize, Sum.inl u ∈ S) :
    ∃ s : Fin p → ℕ, (∀ i, s i ≤ M.length i) ∧ S = M.prefixSet s :=
  M.eq_prefixSet_of_downclosed S hcore (M.connectedSet_arm_downclosed H S hS hcore)

end ArmModel
end TreeForcing
