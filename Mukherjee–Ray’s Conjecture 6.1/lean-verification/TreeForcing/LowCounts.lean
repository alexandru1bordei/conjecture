import TreeForcing.ArmModel

namespace TreeForcing

open scoped BigOperators

namespace ArmModel

private def oneExcept {α : Type*} [DecidableEq α] (i j : α) : ℕ :=
  if j = i then 0 else 1

private theorem sum_oneExcept_add_one {α : Type*} [Fintype α] [DecidableEq α]
    (i : α) : (∑ j, oneExcept i j) + 1 = Fintype.card α := by
  have h : (fun j : α => oneExcept i j + if j = i then 1 else 0) = fun _ => 1 := by
    funext j
    by_cases hj : j = i <;> simp [oneExcept, hj]
  have hs := congrArg (fun f : α → ℕ => ∑ j, f j) h
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using hs

private theorem oneExcept_le {α : Type*} [DecidableEq α] (s : α → ℕ)
    (hz : ∀ i j, s i = 0 → s j = 0 → i = j) (i : α) (hi : s i = 0) :
    ∀ j, oneExcept i j ≤ s j := by
  intro j
  by_cases hji : j = i
  · simp [oneExcept, hji]
  · have hj : s j ≠ 0 := by
      intro hj
      exact hji (hz j i hj hi)
    simp only [oneExcept, if_neg hji]
    omega

theorem sum_add_one_ge_card_of_atMostOneZero {α : Type*} [Fintype α]
    [DecidableEq α] (s : α → ℕ)
    (hz : ∀ i j, s i = 0 → s j = 0 → i = j) :
    Fintype.card α ≤ (∑ i, s i) + 1 := by
  by_cases hex : ∃ i, s i = 0
  · obtain ⟨i, hi⟩ := hex
    have hle := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
      oneExcept_le s hz i hi j)
    have heq := sum_oneExcept_add_one i
    omega
  · have hle : Fintype.card α ≤ ∑ i, s i := by
      calc
        Fintype.card α = ∑ _i : α, 1 := by simp
        _ ≤ ∑ i, s i := Finset.sum_le_sum fun i _ => by
          have hi : s i ≠ 0 := by intro hi; exact hex ⟨i, hi⟩
          omega
    omega

theorem exists_oneExcept_of_sum {α : Type*} [Fintype α] [DecidableEq α]
    (s : α → ℕ) (hz : ∀ i j, s i = 0 → s j = 0 → i = j)
    (hs : (∑ i, s i) + 1 = Fintype.card α) :
    ∃ i, ∀ j, s j = if j = i then 0 else 1 := by
  have hex : ∃ i, s i = 0 := by
    by_contra hn
    have hle : Fintype.card α ≤ ∑ i, s i := by
      calc
        Fintype.card α = ∑ _i : α, 1 := by simp
        _ ≤ ∑ i, s i := Finset.sum_le_sum fun i _ => by
          have hi : s i ≠ 0 := by intro hi; exact hn ⟨i, hi⟩
          omega
    omega
  obtain ⟨i, hi⟩ := hex
  have hlo : ∀ j ∈ (Finset.univ : Finset α), oneExcept i j ≤ s j :=
    fun j _ => oneExcept_le s hz i hi j
  have hsum : (∑ j, oneExcept i j) = ∑ j, s j := by
    have := sum_oneExcept_add_one i
    omega
  have heq := (Finset.sum_eq_sum_iff_of_le hlo).mp hsum
  exact ⟨i, fun j => (heq j (Finset.mem_univ j)).symm⟩

private def starLowMap {p : ℕ} (hp : 0 < p) (h : Fin p → ℕ)
    (hh : ∀ i, 0 < h i) (i : Fin p) :
    {s : Fin p → Fin (p + 1) //
      (star h hh).PrefixAdmissible (fun j => (s j).val) ∧
        (star h hh).coreSize + ∑ j, (s j).val = p} := by
  classical
  refine ⟨fun j => ⟨oneExcept i j, ?_⟩, ?_, ?_⟩
  · unfold oneExcept
    split <;> omega
  · constructor
    · intro j
      simp only [star_length]
      have := hh j
      unfold oneExcept
      split <;> omega
    · intro j k _ hj hk
      simp only [oneExcept] at hj hk
      split at hj <;> split at hk <;> omega
  · have heq := sum_oneExcept_add_one i
    simpa only [Fintype.card_fin, star_coreSize, Nat.add_comm] using heq

theorem star_coefficient_leaves {p : ℕ} (hp : 0 < p) (h : Fin p → ℕ)
    (hh : ∀ i, 0 < h i) : (star h hh).coefficient p = p := by
  classical
  unfold coefficient
  have hinj : Function.Injective (starLowMap hp h hh) := by
    intro i j hij
    have hev := congrArg Fin.val (congrFun (congrArg Subtype.val hij) i)
    by_contra hne
    simpa [starLowMap, oneExcept, hne] using hev
  have hsurj : Function.Surjective (starLowMap hp h hh) := by
    intro s
    have hz : ∀ i j, (s.val i).val = 0 → (s.val j).val = 0 → i = j := by
      intro i j hi hj
      exact s.property.1.2 i j rfl hi hj
    have hs : (∑ i, (s.val i).val) + 1 = Fintype.card (Fin p) := by
      have heq := s.property.2
      simp only [star_coreSize] at heq
      simpa only [Fintype.card_fin, Nat.add_comm] using heq
    obtain ⟨i, hi⟩ := exists_oneExcept_of_sum _ hz hs
    refine ⟨i, Subtype.ext ?_⟩
    funext j
    apply Fin.ext
    exact (hi j).symm
  simpa only [Fintype.card_fin] using
    (Fintype.card_of_bijective ⟨hinj, hsurj⟩).symm

/-- Two adjacent branch vertices, with two arms at the first and `q` arms
at the second.  The connecting edge belongs to the two-vertex core. -/
def double {q : ℕ} (h : Fin (2 + q) → ℕ) (hh : ∀ i, 0 < h i) :
    ArmModel (2 + q) where
  coreSize := 2
  core_pos := by omega
  attach := Fin.append (fun _ : Fin 2 => (0 : Fin 2)) (fun _ : Fin q => (1 : Fin 2))
  length := h
  length_pos := hh

private def doubleLowNat {q : ℕ} (ij : Fin 2 × Fin q) : Fin (2 + q) → ℕ :=
  Fin.append (oneExcept ij.1) (oneExcept ij.2)

private theorem doubleLowNat_admissible {q : ℕ} (h : Fin (2 + q) → ℕ)
    (hh : ∀ i, 0 < h i) (ij : Fin 2 × Fin q) :
    (double h hh).PrefixAdmissible (doubleLowNat ij) := by
  classical
  constructor
  · intro k
    cases k using Fin.addCases <;> rename_i k
    · have hp := hh (Fin.castAdd q k)
      simp only [double, doubleLowNat, Fin.append_left, oneExcept]
      split <;> omega
    · have hp := hh (Fin.natAdd 2 k)
      simp only [double, doubleLowNat, Fin.append_right, oneExcept]
      split <;> omega
  · intro k l hatt hk hl
    cases k using Fin.addCases <;> cases l using Fin.addCases
    · rename_i k l
      have hk' : k = ij.1 := by
        by_contra hne
        simpa [doubleLowNat, oneExcept, hne] using hk
      have hl' : l = ij.1 := by
        by_contra hne
        simpa [doubleLowNat, oneExcept, hne] using hl
      subst k
      subst l
      rfl
    · simpa [double] using hatt
    · simpa [double] using hatt
    · rename_i k l
      have hk' : k = ij.2 := by
        by_contra hne
        simpa [doubleLowNat, oneExcept, hne] using hk
      have hl' : l = ij.2 := by
        by_contra hne
        simpa [doubleLowNat, oneExcept, hne] using hl
      subst k
      subst l
      rfl

private theorem doubleLowNat_size {q : ℕ} (ij : Fin 2 × Fin q) :
    2 + ∑ k, doubleLowNat ij k = 2 + q := by
  have hi := sum_oneExcept_add_one ij.1
  have hj := sum_oneExcept_add_one ij.2
  simp only [Fintype.card_fin] at hi hj
  simp only [Fin.sum_univ_add, doubleLowNat, Fin.append_left, Fin.append_right]
  omega

private def doubleLowMap {q : ℕ} (h : Fin (2 + q) → ℕ)
    (hh : ∀ i, 0 < h i) (ij : Fin 2 × Fin q) :
    {s : Fin (2 + q) → Fin (2 + q + 1) //
      (double h hh).PrefixAdmissible (fun j => (s j).val) ∧
        (double h hh).coreSize + ∑ j, (s j).val = 2 + q} := by
  classical
  refine ⟨fun k => ⟨doubleLowNat ij k, ?_⟩,
    doubleLowNat_admissible h hh ij, doubleLowNat_size ij⟩
  cases k using Fin.addCases <;> rename_i k
  · simp only [doubleLowNat, Fin.append_left, oneExcept]
    split <;> omega
  · simp only [doubleLowNat, Fin.append_right, oneExcept]
    split <;> omega

theorem double_coefficient_leaves {q : ℕ} (hq : 0 < q)
    (h : Fin (2 + q) → ℕ) (hh : ∀ i, 0 < h i) :
    (double h hh).coefficient (2 + q) = 2 * q := by
  classical
  unfold coefficient
  have hinj : Function.Injective (doubleLowMap h hh) := by
    rintro ⟨i, j⟩ ⟨k, l⟩ heq
    have hfirst := congrArg Fin.val
      (congrFun (congrArg Subtype.val heq) (Fin.castAdd q i))
    have hsecond := congrArg Fin.val
      (congrFun (congrArg Subtype.val heq) (Fin.natAdd 2 j))
    have hik : i = k := by
      by_contra hne
      simpa [doubleLowMap, doubleLowNat, oneExcept, hne] using hfirst
    have hjl : j = l := by
      by_contra hne
      simpa [doubleLowMap, doubleLowNat, oneExcept, hne] using hsecond
    simp [hik, hjl]
  have hsurj : Function.Surjective (doubleLowMap h hh) := by
    intro s
    let u : Fin 2 → ℕ := fun i => (s.val (Fin.castAdd q i)).val
    let v : Fin q → ℕ := fun i => (s.val (Fin.natAdd 2 i)).val
    have hu : ∀ i j, u i = 0 → u j = 0 → i = j := by
      intro i j hi hj
      have heq := s.property.1.2 (Fin.castAdd q i) (Fin.castAdd q j)
        (by simp [double]) hi hj
      exact Fin.ext (congrArg (fun k : Fin (2 + q) => k.val) heq)
    have hv : ∀ i j, v i = 0 → v j = 0 → i = j := by
      intro i j hi hj
      have heq := s.property.1.2 (Fin.natAdd 2 i) (Fin.natAdd 2 j)
        (by simp [double]) hi hj
      apply Fin.ext
      have hev := congrArg Fin.val heq
      change 2 + i.val = 2 + j.val at hev
      omega
    have hlu := sum_add_one_ge_card_of_atMostOneZero u hu
    have hlv := sum_add_one_ge_card_of_atMostOneZero v hv
    simp only [Fintype.card_fin] at hlu hlv
    have htotal : (∑ i, u i) + ∑ i, v i = q := by
      have heq := s.property.2
      change 2 + ∑ i, (s.val i).val = 2 + q at heq
      rw [Fin.sum_univ_add] at heq
      change 2 + ((∑ i, u i) + ∑ i, v i) = 2 + q at heq
      omega
    have husum : (∑ i, u i) + 1 = Fintype.card (Fin 2) := by
      simp only [Fintype.card_fin]
      omega
    have hvsum : (∑ i, v i) + 1 = Fintype.card (Fin q) := by
      simp only [Fintype.card_fin]
      omega
    obtain ⟨i, hi⟩ := exists_oneExcept_of_sum u hu husum
    obtain ⟨j, hj⟩ := exists_oneExcept_of_sum v hv hvsum
    refine ⟨(i, j), Subtype.ext ?_⟩
    funext k
    apply Fin.ext
    cases k using Fin.addCases <;> rename_i k
    · simpa [doubleLowMap, doubleLowNat, oneExcept, u] using (hi k).symm
    · simpa [doubleLowMap, doubleLowNat, oneExcept, v] using (hj k).symm
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    (Fintype.card_of_bijective ⟨hinj, hsurj⟩).symm

/-- All surplus vertices go on the first arm; every other arm has length one. -/
def witnessLengths (p n : ℕ) (hp : 0 < p) : Fin p → ℕ :=
  fun i => if i = ⟨0, hp⟩ then n - p - 1 else 1

theorem witnessLengths_pos {p n : ℕ} (hp : 0 < p) (hn : p + 2 ≤ n) :
    ∀ i, 0 < witnessLengths p n hp i := by
  intro i
  unfold witnessLengths
  split <;> omega

theorem sum_witnessLengths {p n : ℕ} (hp : 0 < p) (hn : p + 2 ≤ n) :
    ∑ i, witnessLengths p n hp i = n - 2 := by
  classical
  let z : Fin p := ⟨0, hp⟩
  have hpoint : ∀ i, witnessLengths p n hp i =
      (if i = z then n - p - 1 else 0) + oneExcept z i := by
    intro i
    by_cases hi : i = z <;> simp [witnessLengths, oneExcept, z, hi]
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hz := sum_oneExcept_add_one z
  simp only [Fintype.card_fin] at hz
  omega

def doubleWitness (q n : ℕ) (hn : 2 + q + 2 ≤ n) : ArmModel (2 + q) :=
  double (witnessLengths (2 + q) n (by omega))
    (witnessLengths_pos (by omega) hn)

theorem doubleWitness_order (q n : ℕ) (hn : 2 + q + 2 ≤ n) :
    (doubleWitness q n hn).order = n := by
  change 2 + ∑ i, witnessLengths (2 + q) n (by omega) i = n
  rw [sum_witnessLengths (by omega) hn]
  omega

theorem doubleWitness_coefficient (q n : ℕ) (hq : 0 < q) (hn : 2 + q + 2 ≤ n) :
    (doubleWitness q n hn).coefficient (2 + q) = 2 * q :=
  double_coefficient_leaves hq _ _

theorem coefficient_leaves_of_coreSize_one {p : ℕ} (M : ArmModel p)
    (hp : 0 < p) (hc : M.coreSize = 1) : M.coefficient p = p := by
  rcases M with ⟨c, hcpos, attach, h, hh⟩
  change c = 1 at hc
  subst c
  have hatt : attach = fun _ => (0 : Fin 1) := by
    funext i
    exact Subsingleton.elim _ _
  subst attach
  exact star_coefficient_leaves hp h hh

theorem exists_doubleWitness {p n : ℕ} (hp : 5 ≤ p) (hn : p + 2 ≤ n) :
    ∃ D : ArmModel p, D.coreSize = 2 ∧ D.order = n ∧
      D.coefficient p = 2 * (p - 2) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = 2 + q := ⟨p - 2, by omega⟩
  have hq : 0 < q := by omega
  refine ⟨doubleWitness q n hn, rfl, doubleWitness_order q n hn, ?_⟩
  rw [doubleWitness_coefficient q n hq hn]
  congr 1
  omega

theorem star_low_coefficient_strictly_beaten {p n : ℕ} (hp : 5 ≤ p)
    (hn : p + 2 ≤ n) (M : ArmModel p) (hc : M.coreSize = 1) :
    ∃ D : ArmModel p, D.order = n ∧ M.coefficient p < D.coefficient p := by
  obtain ⟨D, _, hord, hcoeff⟩ := exists_doubleWitness hp hn
  refine ⟨D, hord, ?_⟩
  rw [coefficient_leaves_of_coreSize_one M (by omega) hc, hcoeff]
  omega

end ArmModel

end TreeForcing
