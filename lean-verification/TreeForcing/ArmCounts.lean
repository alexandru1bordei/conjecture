import TreeForcing.ArmModel

namespace TreeForcing.ArmModel

open scoped BigOperators

variable {p : ℕ}

noncomputable def compositions (p d : ℕ) : Finset (Fin p → Fin (d + 1)) := by
  classical
  exact Finset.univ.filter (fun a => ∑ i, (a i).val = d)

noncomputable def omissionSet (M : ArmModel p) (d : ℕ) :
    Finset (Fin p → Fin (d + 1)) := by
  classical
  exact Finset.univ.filter (fun a =>
    M.Admissible (fun i => (a i).val) ∧ ∑ i, (a i).val = d)

theorem omissionCount_eq_card (M : ArmModel p) (d : ℕ) :
    M.omissionCount d = (M.omissionSet d).card := by
  classical
  simp [omissionCount, omissionSet, Fintype.card_subtype]

@[simp] theorem mem_compositions (d : ℕ) (a : Fin p → Fin (d + 1)) :
    a ∈ compositions p d ↔ ∑ i, (a i).val = d := by
  classical
  simp [compositions]

@[simp] theorem mem_omissionSet (M : ArmModel p) (d : ℕ)
    (a : Fin p → Fin (d + 1)) :
    a ∈ M.omissionSet d ↔
      M.Admissible (fun i => (a i).val) ∧ ∑ i, (a i).val = d := by
  classical
  simp [omissionSet]

theorem omissionSet_subset_compositions (M : ArmModel p) (d : ℕ) :
    M.omissionSet d ⊆ compositions p d := by
  classical
  intro a ha
  exact (mem_compositions d a).2 ((mem_omissionSet M d a).1 ha).2

def spike (p d : ℕ) (j : Fin p) : Fin p → Fin (d + 1) :=
  fun i => if i = j then ⟨d, by omega⟩ else 0

@[simp] theorem spike_self (d : ℕ) (j : Fin p) : (spike p d j j).val = d := by
  simp [spike]

@[simp] theorem spike_other (d : ℕ) (i j : Fin p) (hij : i ≠ j) :
    (spike p d j i).val = 0 := by
  simp [spike, hij]

@[simp] theorem sum_spike (d : ℕ) (j : Fin p) :
    ∑ i, (spike p d j i).val = d := by
  classical
  calc
    (∑ i, (spike p d j i).val) = ∑ i, (if i = j then d else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i = j <;> simp [spike, h]
    _ = d := by simp

theorem spike_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (spike p d) := by
  intro i j hij
  by_contra hne
  have hv := congrArg (fun a : Fin p → Fin (d + 1) => (a i).val) hij
  simp [spike, hne] at hv
  omega

theorem component_le_sum (a : Fin p → ℕ) (i : Fin p) : a i ≤ ∑ j, a j := by
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem two_components_le_sum (a : Fin p → ℕ) {i j : Fin p} (hij : i ≠ j) :
    a i + a j ≤ ∑ k, a k := by
  classical
  calc
    a i + a j = ∑ k ∈ ({i, j} : Finset (Fin p)), a k := by simp [hij]
    _ ≤ ∑ k, a k := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (by intros; omega)

theorem admissible_of_small_sum (M : ArmModel p) (a : Fin p → ℕ)
    {t d : ℕ} (_ht : 0 < t) (hlen : ∀ i, t ≤ M.length i)
    (hbound : ∀ i, a i ≤ M.length i) (hsum : ∑ i, a i = d)
    (hd : d < 2 * t) : M.Admissible a := by
  refine ⟨hbound, ?_⟩
  intro i j _ hi hj
  by_contra hij
  have hpair := two_components_le_sum a hij
  have hli := hlen i
  have hlj := hlen j
  omega

theorem omissionSet_eq_compositions_of_le (M : ArmModel p) {t d : ℕ}
    (ht : 0 < t) (hlen : ∀ i, t ≤ M.length i) (hd : d ≤ t) :
    M.omissionSet d = compositions p d := by
  classical
  apply Finset.Subset.antisymm (omissionSet_subset_compositions M d)
  intro a ha
  have hsum := (mem_compositions d a).1 ha
  apply (mem_omissionSet M d a).2
  refine ⟨admissible_of_small_sum M _ ht hlen ?_ hsum (by omega), hsum⟩
  intro i
  have := component_le_sum (fun j => (a j).val) i
  have := hlen i
  omega

theorem strict_count_of_short_arm (M B : ArmModel p) {t : ℕ}
    (ht : 0 < t) (hB : ∀ i, t ≤ B.length i) (j : Fin p)
    (hj : M.length j < t) :
    M.omissionCount (M.length j + 1) < B.omissionCount (M.length j + 1) := by
  classical
  let d := M.length j + 1
  have hBd : B.omissionSet d = compositions p d :=
    omissionSet_eq_compositions_of_le B ht hB (by dsimp [d]; omega)
  rw [omissionCount_eq_card, omissionCount_eq_card, hBd]
  apply Finset.card_lt_card
  apply (ssubset_iff_subset_ne).2
  refine ⟨omissionSet_subset_compositions M d, ?_⟩
  intro heq
  have hm : spike p d j ∈ M.omissionSet d := by
    rw [heq]
    simp
  have hb := ((mem_omissionSet M d _).1 hm).1.1 j
  simp [d] at hb

noncomputable def shortArms (M : ArmModel p) (t : ℕ) : Finset (Fin p) := by
  classical
  exact Finset.univ.filter (fun i => M.length i = t)

@[simp] theorem mem_shortArms (M : ArmModel p) (t : ℕ) (i : Fin p) :
    i ∈ M.shortArms t ↔ M.length i = t := by
  classical
  simp [shortArms]

noncomputable def forbiddenSet (M : ArmModel p) (t : ℕ) :
    Finset (Fin p → Fin (t + 2)) := by
  classical
  exact (M.shortArms t).image (spike p (t + 1))

theorem forbiddenSet_subset_compositions (M : ArmModel p) (t : ℕ) :
    M.forbiddenSet t ⊆ compositions p (t + 1) := by
  classical
  intro a ha
  rcases Finset.mem_image.1 ha with ⟨i, _, rfl⟩
  simp

theorem card_forbiddenSet (M : ArmModel p) (t : ℕ) :
    (M.forbiddenSet t).card = (M.shortArms t).card := by
  classical
  exact Finset.card_image_of_injective _ (spike_injective (by omega))

theorem violation_iff_spike (M : ArmModel p) {t : ℕ}
    (hlen : ∀ i, t ≤ M.length i) (a : Fin p → Fin (t + 2))
    (hsum : ∑ i, (a i).val = t + 1) :
    (¬ ∀ i, (a i).val ≤ M.length i) ↔ a ∈ M.forbiddenSet t := by
  classical
  constructor
  · intro hb
    push Not at hb
    rcases hb with ⟨i, hi⟩
    have hisum := component_le_sum (fun j => (a j).val) i
    have hilength := hlen i
    have hv : (a i).val = t + 1 := by omega
    have hl : M.length i = t := by omega
    apply Finset.mem_image.2
    refine ⟨i, (mem_shortArms M t i).2 hl, ?_⟩
    ext j
    by_cases hji : j = i
    · subst j
      simpa using hv.symm
    · have hpair := two_components_le_sum (fun k => (a k).val) hji
      have haj : (a j).val = 0 := by omega
      simp [spike, hji, haj]
  · intro ha hb
    rcases Finset.mem_image.1 ha with ⟨i, hi, rfl⟩
    have hl := (mem_shortArms M t i).1 hi
    have hi' := hb i
    simp [hl] at hi'

theorem omissionSet_eq_sdiff_forbidden (M : ArmModel p) {t : ℕ}
    (ht : 2 ≤ t) (hlen : ∀ i, t ≤ M.length i) :
    M.omissionSet (t + 1) = compositions p (t + 1) \ M.forbiddenSet t := by
  classical
  ext a
  constructor
  · intro ha
    rcases (mem_omissionSet M (t + 1) a).1 ha with ⟨had, hsum⟩
    apply Finset.mem_sdiff.2
    refine ⟨(mem_compositions _ a).2 hsum, ?_⟩
    intro hbad
    exact ((violation_iff_spike M hlen a hsum).2 hbad) had.1
  · intro ha
    rcases Finset.mem_sdiff.1 ha with ⟨hcomp, hnot⟩
    have hsum := (mem_compositions _ a).1 hcomp
    have hb : ∀ i, (a i).val ≤ M.length i := by
      by_contra h
      exact hnot ((violation_iff_spike M hlen a hsum).1 h)
    apply (mem_omissionSet M (t + 1) a).2
    exact ⟨admissible_of_small_sum M _ (by omega) hlen hb hsum (by omega), hsum⟩

theorem count_add_short_eq_compositions (M : ArmModel p) {t : ℕ}
    (ht : 2 ≤ t) (hlen : ∀ i, t ≤ M.length i) :
    M.omissionCount (t + 1) + (M.shortArms t).card =
      (compositions p (t + 1)).card := by
  classical
  rw [omissionCount_eq_card, omissionSet_eq_sdiff_forbidden M ht hlen,
    ← card_forbiddenSet M t]
  exact Finset.card_sdiff_add_card_eq_card (forbiddenSet_subset_compositions M t)

theorem count_strict_of_more_short (M B : ArmModel p) {t : ℕ}
    (ht : 2 ≤ t) (hM : ∀ i, t ≤ M.length i) (hB : ∀ i, t ≤ B.length i)
    (hshort : (B.shortArms t).card < (M.shortArms t).card) :
    M.omissionCount (t + 1) < B.omissionCount (t + 1) := by
  have hcm := count_add_short_eq_compositions M ht hM
  have hcb := count_add_short_eq_compositions B ht hB
  omega

theorem sum_length_add_short_ge (M : ArmModel p) {t : ℕ}
    (hlen : ∀ i, t ≤ M.length i) :
    p * (t + 1) ≤ (∑ i, M.length i) + (M.shortArms t).card := by
  classical
  have hs : (∑ _i : Fin p, (t + 1)) ≤
      ∑ i, (M.length i + if M.length i = t then 1 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    have hi := hlen i
    split_ifs with h <;> omega
  simpa [Finset.sum_add_distrib, shortArms] using hs

theorem sum_length_add_short_eq (B : ArmModel p) {t : ℕ}
    (hlen : ∀ i, B.length i = t ∨ B.length i = t + 1) :
    (∑ i, B.length i) + (B.shortArms t).card = p * (t + 1) := by
  classical
  have hs : (∑ i, (B.length i + if B.length i = t then 1 else 0)) =
      ∑ _i : Fin p, (t + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    rcases hlen i with h | h <;> simp [h]
  simpa [Finset.sum_add_distrib, shortArms] using hs

theorem more_short_of_sum_lt (M B : ArmModel p) {t : ℕ}
    (hM : ∀ i, t ≤ M.length i)
    (hB : ∀ i, B.length i = t ∨ B.length i = t + 1)
    (hsum : (∑ i, M.length i) < ∑ i, B.length i) :
    (B.shortArms t).card < (M.shortArms t).card := by
  have hm := sum_length_add_short_ge M hM
  have hb := sum_length_add_short_eq B hB
  omega

/-- Any positive arm system whose total arm length is smaller than a balanced
system loses to it in some omission coefficient. This holds for every
attachment pattern, because the distinguishing coefficient precedes all
possible double saturations. -/
theorem exists_strict_count_of_sum_lt (M B : ArmModel p) {t : ℕ}
    (ht : 2 ≤ t)
    (hB : ∀ i, B.length i = t ∨ B.length i = t + 1)
    (hsum : (∑ i, M.length i) < ∑ i, B.length i) :
    ∃ d, M.omissionCount d < B.omissionCount d := by
  classical
  have hBmin : ∀ i, t ≤ B.length i := by
    intro i
    rcases hB i with h | h <;> omega
  by_cases hshort : ∃ j, M.length j < t
  · rcases hshort with ⟨j, hj⟩
    exact ⟨M.length j + 1, strict_count_of_short_arm M B (by omega) hBmin j hj⟩
  · have hMmin : ∀ i, t ≤ M.length i := by
      intro i
      by_contra hi
      apply hshort
      exact ⟨i, by omega⟩
    exact ⟨t + 1, count_strict_of_more_short M B ht hMmin hBmin
      (more_short_of_sum_lt M B hMmin hB hsum)⟩

theorem omission_degree_le_order_of_pos (M : ArmModel p) {d : ℕ}
    (hpos : 0 < M.omissionCount d) : d ≤ M.order := by
  classical
  change 0 < Fintype.card {a : Fin p → Fin (d + 1) //
    M.Admissible (fun i => (a i).val) ∧ ∑ i, (a i).val = d} at hpos
  obtain ⟨⟨a, ha, hs⟩⟩ := Fintype.card_pos_iff.mp hpos
  have hsum : (∑ i, (a i).val) ≤ ∑ i, M.length i := by
    apply Finset.sum_le_sum
    intro i _
    exact ha.1 i
  unfold order
  omega

theorem exists_bounded_strict_count_of_sum_lt (M B : ArmModel p) {t : ℕ}
    (ht : 2 ≤ t)
    (hB : ∀ i, B.length i = t ∨ B.length i = t + 1)
    (hsum : (∑ i, M.length i) < ∑ i, B.length i) :
    ∃ d ≤ B.order, M.omissionCount d < B.omissionCount d := by
  obtain ⟨d, hd⟩ := exists_strict_count_of_sum_lt M B ht hB hsum
  exact ⟨d, omission_degree_le_order_of_pos B (by omega), hd⟩

theorem nonStar_separation (M B : ArmModel p) {t : ℕ}
    (ht : 2 ≤ t) (hBcore : B.coreSize = 1)
    (hB : ∀ i, B.length i = t ∨ B.length i = t + 1)
    (hMcore : 2 ≤ M.coreSize) (horder : M.order = B.order) :
    ∃ d ≤ B.order, M.omissionCount d < B.omissionCount d := by
  apply exists_bounded_strict_count_of_sum_lt M B ht hB
  unfold order at horder
  omega

end TreeForcing.ArmModel
