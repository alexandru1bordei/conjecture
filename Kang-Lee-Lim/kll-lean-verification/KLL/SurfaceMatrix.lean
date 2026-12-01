import KLL.Flips

namespace KLL

abbrev SurfaceEdge := ℕ × ℕ

/-- Signed clockwise adjacency contributed by the triangle with cyclic
vertices `a<b<c`, including its boundary sides. -/
def triangleAdj (a b c : ℕ) : Matrix SurfaceEdge SurfaceEdge ℤ := fun i j =>
  (if i = (a,b) ∧ j = (a,c) then 1 else 0) +
  (if i = (b,c) ∧ j = (a,b) then 1 else 0) +
  (if i = (a,c) ∧ j = (b,c) then 1 else 0) -
  (if i = (a,c) ∧ j = (a,b) then 1 else 0) -
  (if i = (a,b) ∧ j = (b,c) then 1 else 0) -
  (if i = (b,c) ∧ j = (a,c) then 1 else 0)

lemma triangleAdj_row_zero (a b c : ℕ) (i : SurfaceEdge)
    (hab : i ≠ (a,b)) (hbc : i ≠ (b,c)) (hac : i ≠ (a,c)) :
    ∀ j, triangleAdj a b c i j = 0 := by
  intro j
  simp [triangleAdj, hab, hbc, hac]

lemma triangleAdj_col_zero (a b c : ℕ) (j : SurfaceEdge)
    (hab : j ≠ (a,b)) (hbc : j ≠ (b,c)) (hac : j ≠ (a,c)) :
    ∀ i, triangleAdj a b c i j = 0 := by
  intro i
  simp [triangleAdj, hab, hbc, hac]

namespace Triangulation

/-- Actual signed adjacency, obtained by summing contributions from the
triangles of the triangulation. Boundary sides are retained as supplementary
frozen labels; all absent edges have zero rows and columns. -/
def adjacency {u v : ℕ} (T : Triangulation u v) : Matrix SurfaceEdge SurfaceEdge ℤ :=
  match T with
  | .edge _ => 0
  | .split w _ _ L R => triangleAdj u w v + L.adjacency + R.adjacency

lemma adjacency_row_zero_of_not_mem {u v : ℕ} (T : Triangulation u v)
    (e : SurfaceEdge) (he : e ∉ T.edges) : ∀ j, T.adjacency e j = 0 := by
  induction T with
  | edge u => simp [adjacency]
  | @split u v w huw hwv L R ihL ihR =>
      have hL : e ∉ L.edges := by
        intro h
        exact he (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      have hR : e ∉ R.edges := by
        intro h
        exact he (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      have heuw : e ≠ (u,w) := by
        intro h; apply hL; rw [h]; exact L.root_mem_edges
      have hewv : e ≠ (w,v) := by
        intro h; apply hR; rw [h]; exact R.root_mem_edges
      have heuv : e ≠ (u,v) := by
        intro h; apply he; rw [h]; exact root_mem_edges _
      intro j
      simp only [adjacency, Matrix.add_apply, triangleAdj_row_zero u w v e heuw hewv heuv j,
        ihL hL j, ihR hR j, add_zero]

lemma adjacency_col_zero_of_not_mem {u v : ℕ} (T : Triangulation u v)
    (e : SurfaceEdge) (he : e ∉ T.edges) : ∀ i, T.adjacency i e = 0 := by
  induction T with
  | edge u => simp [adjacency]
  | @split u v w huw hwv L R ihL ihR =>
      have hL : e ∉ L.edges := by
        intro h
        exact he (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
      have hR : e ∉ R.edges := by
        intro h
        exact he (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
      have heuw : e ≠ (u,w) := by
        intro h; apply hL; rw [h]; exact L.root_mem_edges
      have hewv : e ≠ (w,v) := by
        intro h; apply hR; rw [h]; exact R.root_mem_edges
      have heuv : e ≠ (u,v) := by
        intro h; apply he; rw [h]; exact root_mem_edges _
      intro i
      simp only [adjacency, Matrix.add_apply, triangleAdj_col_zero u w v e heuw hewv heuv i,
        ihL hL i, ihR hR i, add_zero]

end Triangulation

/-- A concrete cyclic quadrilateral inside a marked polygon. -/
structure SurfaceQuad where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  hab : a < b
  hbc : b < c
  hcd : c < d

namespace SurfaceQuad

def oldEdge (Q : SurfaceQuad) : SurfaceEdge := (Q.a,Q.c)
def newEdge (Q : SurfaceQuad) : SurfaceEdge := (Q.b,Q.d)
def beforeAdj (Q : SurfaceQuad) : Matrix SurfaceEdge SurfaceEdge ℤ :=
  triangleAdj Q.a Q.b Q.c + triangleAdj Q.a Q.c Q.d
def afterAdj (Q : SurfaceQuad) : Matrix SurfaceEdge SurfaceEdge ℤ :=
  triangleAdj Q.a Q.b Q.d + triangleAdj Q.b Q.c Q.d

def labels (Q : SurfaceQuad) : Fin 5 → SurfaceEdge :=
  ![(Q.a,Q.b),(Q.b,Q.c),(Q.c,Q.d),(Q.a,Q.d),Q.oldEdge]

lemma old_ne_new (Q : SurfaceQuad) : Q.oldEdge ≠ Q.newEdge := by
  intro h
  have hh := congrArg Prod.fst h
  simp only [oldEdge, newEdge] at hh
  have := Q.hab
  omega

lemma labels_injective (Q : SurfaceQuad) : Function.Injective Q.labels := by
  intro i j h
  have hab := Q.hab
  have hbc := Q.hbc
  have hcd := Q.hcd
  fin_cases i <;> fin_cases j <;>
    simp [labels, oldEdge, Prod.mk.injEq] at h ⊢ <;> omega

/-- Classify an arbitrary edge by its local quadrilateral label. -/
noncomputable def index (Q : SurfaceQuad) (e : SurfaceEdge) : Option (Fin 5) :=
  if h : ∃ i, Q.labels i = e then some (Classical.choose h) else none

lemma index_eq_some_iff (Q : SurfaceQuad) (e : SurfaceEdge) (i : Fin 5) :
    Q.index e = some i ↔ Q.labels i = e := by
  unfold index
  split_ifs with h
  · have hc := Classical.choose_spec h
    constructor
    · intro he
      have he' : Classical.choose h = i := Option.some.inj he
      simpa [he'] using hc
    · intro he
      congr 1
      exact Q.labels_injective (hc.trans he.symm)
  · simp only [reduceCtorEq, false_iff]
    intro he
    exact h ⟨i, he⟩

@[simp] lemma index_label (Q : SurfaceQuad) (i : Fin 5) :
    Q.index (Q.labels i) = some i := (Q.index_eq_some_iff _ _).mpr rfl

lemma index_none_iff (Q : SurfaceQuad) (e : SurfaceEdge) :
    Q.index e = none ↔ ∀ i, Q.labels i ≠ e := by
  constructor
  · intro h i hi
    have hs := (Q.index_eq_some_iff e i).mpr hi
    rw [h] at hs
    contradiction
  · intro h
    cases he : Q.index e with
    | none => rfl
    | some i => exact False.elim (h i ((Q.index_eq_some_iff e i).mp he))

end SurfaceQuad
end KLL
