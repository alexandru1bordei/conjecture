import KLL.Geometry

/-!
# Maximal noncrossing chord sets are recursive polygon triangulations

This file supplies the completeness bridge for the recursive model in
`Geometry`: the inputs below are arbitrary finite maximal noncrossing sets
of ordinary polygon edges, not already triangle-strip certificates.
-/

namespace KLL

/-- The usual strict interlacing criterion for two straight polygon chords. -/
def ChordsCross (i j k l : ℕ) : Prop :=
  (i < k ∧ k < j ∧ j < l) ∨ (k < i ∧ i < l ∧ l < j)

theorem ChordsCross.symm {i j k l : ℕ} (h : ChordsCross i j k l) :
    ChordsCross k l i j := by
  unfold ChordsCross at *
  tauto

/-- An arbitrary finite maximal noncrossing edge set on consecutive polygon
vertices. Boundary edges need not be assumed: maximality forces them. -/
structure MaximalNoncrossing (a v : ℕ) where
  edges : Finset (ℕ × ℕ)
  bounds : ∀ {i j : ℕ}, (i, j) ∈ edges → a ≤ i ∧ i < j ∧ j ≤ v
  noncrossing : ∀ {i j k l : ℕ}, (i, j) ∈ edges → (k, l) ∈ edges →
    ¬ ChordsCross i j k l
  maximal : ∀ {i j : ℕ}, a ≤ i → i < j → j ≤ v →
    (∀ {k l : ℕ}, (k, l) ∈ edges → ¬ ChordsCross i j k l) → (i, j) ∈ edges

namespace MaximalNoncrossing

theorem root_mem {a v : ℕ} (E : MaximalNoncrossing a v) (hav : a < v) :
    (a, v) ∈ E.edges := by
  apply E.maximal (by omega) hav (by omega)
  intro i j hij hc
  have := E.bounds hij
  unfold ChordsCross at hc
  omega

theorem consecutive_mem {a v i : ℕ} (E : MaximalNoncrossing a v)
    (hai : a ≤ i) (hiv : i + 1 ≤ v) : (i, i + 1) ∈ E.edges := by
  apply E.maximal hai (by omega) hiv
  intro k l hkl hc
  have := E.bounds hkl
  unfold ChordsCross at hc
  omega

/-- Restrict along any edge already in the maximal noncrossing set. -/
def restrict {a v : ℕ} (E : MaximalNoncrossing a v) (p q : ℕ)
    (hap : a ≤ p) (hpq : p < q) (hqv : q ≤ v) (hroot : (p, q) ∈ E.edges) :
    MaximalNoncrossing p q where
  edges := E.edges.filter (fun e => p ≤ e.1 ∧ e.2 ≤ q)
  bounds := by
    intro i j hij
    simp only [Finset.mem_filter] at hij
    have := E.bounds hij.1
    exact ⟨hij.2.1, by omega, hij.2.2⟩
  noncrossing := by
    intro i j k l hij hkl
    exact E.noncrossing (Finset.mem_filter.mp hij).1 (Finset.mem_filter.mp hkl).1
  maximal := by
    intro i j hpi hij hjq hcompat
    have hglobal : ∀ {k l : ℕ}, (k, l) ∈ E.edges → ¬ ChordsCross i j k l := by
      intro k l hkl hc
      have hb := E.bounds hkl
      have hbarrier := E.noncrossing hroot hkl
      have hinside : p ≤ k ∧ l ≤ q := by
        unfold ChordsCross at hc hbarrier
        omega
      exact hcompat (Finset.mem_filter.mpr ⟨hkl, hinside⟩) hc
    exact Finset.mem_filter.mpr ⟨E.maximal (by omega) hij (by omega) hglobal,
      hpi, hjq⟩

@[simp] theorem mem_restrict {a v p q i j : ℕ} (E : MaximalNoncrossing a v)
    (hap : a ≤ p) (hpq : p < q) (hqv : q ≤ v) (hroot : (p, q) ∈ E.edges) :
    (i, j) ∈ (E.restrict p q hap hpq hqv hroot).edges ↔
      (i, j) ∈ E.edges ∧ p ≤ i ∧ j ≤ q := by
  simp [restrict]

/-- The largest non-final neighbor of the first polygon vertex determines
the triangle incident to the rooted boundary edge. -/
theorem exists_split {a v : ℕ} (E : MaximalNoncrossing a v)
    (hav : a + 1 < v) :
    ∃ w : ℕ, a < w ∧ w < v ∧ (a, w) ∈ E.edges ∧ (w, v) ∈ E.edges ∧
      (∀ j : ℕ, j < v → (a, j) ∈ E.edges → j ≤ w) := by
  classical
  let N : Finset ℕ := (Finset.range v).filter (fun w => a < w ∧ (a, w) ∈ E.edges)
  have hmem : a + 1 ∈ N := by
    simp only [N, Finset.mem_filter, Finset.mem_range]
    exact ⟨hav, by omega, E.consecutive_mem (by omega) (by omega)⟩
  have hN : N.Nonempty := ⟨a + 1, hmem⟩
  let w : ℕ := N.max' hN
  have hwN : w ∈ N := Finset.max'_mem N hN
  have hw : w < v ∧ a < w ∧ (a, w) ∈ E.edges := by
    simpa only [N, Finset.mem_filter, Finset.mem_range] using hwN
  have hmax : ∀ j : ℕ, j < v → (a, j) ∈ E.edges → j ≤ w := by
    intro j hjv haj
    have haj' := E.bounds haj
    exact Finset.le_max' N j (by simpa [N] using And.intro hjv (And.intro (by omega) haj))
  have hwv : (w, v) ∈ E.edges := by
    apply E.maximal (by omega) hw.1 (by omega)
    intro i j hij hc
    have hb := E.bounds hij
    have hnc := E.noncrossing hw.2.2 hij
    have hia : i = a := by
      unfold ChordsCross at hc hnc
      omega
    subst i
    have hjv : j < v := by unfold ChordsCross at hc; omega
    have hjw := hmax j hjv hij
    unfold ChordsCross at hc
    omega
  exact ⟨w, hw.2.1, hw.1, hw.2.2, hwv, hmax⟩

theorem split_edges {a v w : ℕ} (E : MaximalNoncrossing a v)
    (haw : a < w) (hwv : w < v) (hawE : (a, w) ∈ E.edges)
    (hwvE : (w, v) ∈ E.edges)
    (hmax : ∀ j : ℕ, j < v → (a, j) ∈ E.edges → j ≤ w) :
    E.edges = insert (a, v)
      ((E.restrict a w (by omega) haw (by omega) hawE).edges ∪
       (E.restrict w v (by omega) hwv (by omega) hwvE).edges) := by
  ext e
  rcases e with ⟨i, j⟩
  simp only [Finset.mem_insert, Finset.mem_union, mem_restrict]
  constructor
  · intro hij
    have hb := E.bounds hij
    by_cases hjw : j ≤ w
    · exact Or.inr (Or.inl ⟨hij, hb.1, hjw⟩)
    · by_cases hwi : w ≤ i
      · exact Or.inr (Or.inr ⟨hij, hwi, hb.2.2⟩)
      · have hnc := E.noncrossing hawE hij
        have hia : i = a := by unfold ChordsCross at hnc; omega
        have hjv : j = v := by
          by_contra hne
          have hmax' := hmax j (by omega) (by simpa [hia] using hij)
          omega
        subst i
        subst j
        exact Or.inl rfl
  · rintro (h | h | h)
    · cases h
      exact E.root_mem (by omega)
    · exact h.1
    · exact h.1

/-- Every ordinary maximal noncrossing polygon chord set has a recursive
triangulation with exactly the same edges. There is no strip or polynomial
assumption in this completeness theorem. -/
theorem exists_recursive {a v : ℕ} (E : MaximalNoncrossing a v) (hav : a < v) :
    ∃ T : Triangulation a v, T.edges = E.edges := by
  have main : ∀ n a v : ℕ, v - a = n → a < v →
      ∀ E : MaximalNoncrossing a v, ∃ T : Triangulation a v, T.edges = E.edges := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a v hlen hav E
      by_cases hunit : v = a + 1
      · subst v
        refine ⟨.edge a, ?_⟩
        ext e
        rcases e with ⟨i, j⟩
        simp only [Triangulation.edges, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl⟩
          exact E.root_mem (by omega)
        · intro hij
          have := E.bounds hij
          omega
      · obtain ⟨w, haw, hwv, hawE, hwvE, hmax⟩ := E.exists_split (by omega)
        let EL := E.restrict a w (by omega) haw (by omega) hawE
        let ER := E.restrict w v (by omega) hwv (by omega) hwvE
        obtain ⟨TL, hTL⟩ := ih (w - a) (by omega) a w rfl haw EL
        obtain ⟨TR, hTR⟩ := ih (v - w) (by omega) w v rfl hwv ER
        refine ⟨.split w haw hwv TL TR, ?_⟩
        simp only [Triangulation.edges, hTL, hTR]
        exact (E.split_edges haw hwv hawE hwvE hmax).symm
  exact main (v - a) a v rfl hav E

/-- Choose the proved recursive realization of an arbitrary ordinary
maximal noncrossing triangulation. -/
noncomputable def toRecursive {a v : ℕ} (E : MaximalNoncrossing a v) (hav : a < v) :
    Triangulation a v := Classical.choose (E.exists_recursive hav)

@[simp] theorem toRecursive_edges {a v : ℕ} (E : MaximalNoncrossing a v) (hav : a < v) :
    (E.toRecursive hav).edges = E.edges := Classical.choose_spec (E.exists_recursive hav)

end MaximalNoncrossing
end KLL
