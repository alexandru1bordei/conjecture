import KLL.SurfacePatch
import KLL.MatrixFlip

namespace KLL
namespace SurfaceQuad

/-- The old diagonal's label is retained after mutation by swapping the two
geometric diagonals in the universal edge-label type. -/
def edgeSwap (Q : SurfaceQuad) : Equiv.Perm SurfaceEdge :=
  Equiv.swap Q.oldEdge Q.newEdge

@[simp] lemma edgeSwap_old (Q : SurfaceQuad) : Q.edgeSwap Q.oldEdge = Q.newEdge := by
  simp [edgeSwap]
@[simp] lemma edgeSwap_new (Q : SurfaceQuad) : Q.edgeSwap Q.newEdge = Q.oldEdge := by
  simp [edgeSwap]
@[simp] lemma edgeSwap_invol (Q : SurfaceQuad) (e : SurfaceEdge) :
    Q.edgeSwap (Q.edgeSwap e) = e := by simp [edgeSwap]

lemma labels_ne_new (Q : SurfaceQuad) (i : Fin 5) : Q.labels i ≠ Q.newEdge := by
  have h₁ := Q.hab
  have h₂ := Q.hbc
  have h₃ := Q.hcd
  intro h
  fin_cases i <;> simp [labels, oldEdge, newEdge, Prod.mk.injEq] at h <;> omega

lemma edgeSwap_label (Q : SurfaceQuad) (i : Fin 5) :
    Q.edgeSwap (Q.labels i) = if i = 4 then Q.newEdge else Q.labels i := by
  by_cases hi : i = 4
  · subst i
    simp [labels]
  · have hold : Q.labels i ≠ Q.oldEdge := by
      intro h
      have hh : Q.labels i = Q.labels 4 := by simpa [labels] using h
      exact hi (Q.labels_injective hh)
    have hnew := Q.labels_ne_new i
    simp [edgeSwap, Equiv.swap_apply_def, hold, hnew, hi]

@[simp] lemma index_old (Q : SurfaceQuad) : Q.index Q.oldEdge = some 4 := by
  simpa [labels] using Q.index_label 4

lemma index_old_iff (Q : SurfaceQuad) (e : SurfaceEdge) :
    Q.index e = some 4 ↔ e = Q.oldEdge := by
  rw [Q.index_eq_some_iff]
  simp [labels, eq_comm]

private lemma before_row_none (Q : SurfaceQuad) (e : SurfaceEdge)
    (he : Q.index e = none) : ∀ j, Q.beforeAdj e j = 0 := by
  have hn := (Q.index_none_iff e).mp he
  have h0 : e ≠ (Q.a,Q.b) := by simpa [labels] using Ne.symm (hn 0)
  have h1 : e ≠ (Q.b,Q.c) := by simpa [labels] using Ne.symm (hn 1)
  have h2 : e ≠ (Q.c,Q.d) := by simpa [labels] using Ne.symm (hn 2)
  have h3 : e ≠ (Q.a,Q.d) := by simpa [labels] using Ne.symm (hn 3)
  have h4 : e ≠ (Q.a,Q.c) := by simpa [labels, oldEdge] using Ne.symm (hn 4)
  intro j
  simp only [beforeAdj, Matrix.add_apply,
    triangleAdj_row_zero _ _ _ e h0 h1 h4 j,
    triangleAdj_row_zero _ _ _ e h4 h2 h3 j, add_zero]

private lemma before_col_none (Q : SurfaceQuad) (e : SurfaceEdge)
    (he : Q.index e = none) : ∀ i, Q.beforeAdj i e = 0 := by
  have hn := (Q.index_none_iff e).mp he
  have h0 : e ≠ (Q.a,Q.b) := by simpa [labels] using Ne.symm (hn 0)
  have h1 : e ≠ (Q.b,Q.c) := by simpa [labels] using Ne.symm (hn 1)
  have h2 : e ≠ (Q.c,Q.d) := by simpa [labels] using Ne.symm (hn 2)
  have h3 : e ≠ (Q.a,Q.d) := by simpa [labels] using Ne.symm (hn 3)
  have h4 : e ≠ (Q.a,Q.c) := by simpa [labels, oldEdge] using Ne.symm (hn 4)
  intro j
  simp only [beforeAdj, Matrix.add_apply,
    triangleAdj_col_zero _ _ _ e h0 h1 h4 j,
    triangleAdj_col_zero _ _ _ e h4 h2 h3 j, add_zero]

/-- The actual two incident triangles are exactly the verified five-label patch. -/
theorem beforeAdj_eq_pull (Q : SurfaceQuad) :
    Q.beforeAdj = FlipPatch.pull Q.index FlipPatch.before := by
  ext i j
  cases hi : Q.index i with
  | none => simp [FlipPatch.pull, hi, Q.before_row_none i hi j]
  | some ki =>
      cases hj : Q.index j with
      | none => simp [FlipPatch.pull, hi, hj, Q.before_col_none j hj i]
      | some kj =>
          have hei := (Q.index_eq_some_iff i ki).mp hi
          have hej := (Q.index_eq_some_iff j kj).mp hj
          rw [← hei, ← hej]
          simp only [FlipPatch.pull, Q.index_label]
          have hab : Q.a ≠ Q.b := ne_of_lt Q.hab
          have hbc : Q.b ≠ Q.c := ne_of_lt Q.hbc
          have hcd : Q.c ≠ Q.d := ne_of_lt Q.hcd
          have hac : Q.a ≠ Q.c := ne_of_lt (Q.hab.trans Q.hbc)
          have hbd : Q.b ≠ Q.d := ne_of_lt (Q.hbc.trans Q.hcd)
          have had : Q.a ≠ Q.d := ne_of_lt (Q.hab.trans (Q.hbc.trans Q.hcd))
          fin_cases ki <;> fin_cases kj <;>
            simp [beforeAdj, triangleAdj, labels, oldEdge, FlipPatch.before,
              hab, hbc, hcd, hac, hbd, had, Ne.symm hab, Ne.symm hbc,
              Ne.symm hcd, Ne.symm hac, Ne.symm hbd, Ne.symm had]

private lemma swapped_not_label (Q : SurfaceQuad) (e : SurfaceEdge)
    (he : Q.index e = none) (i : Fin 5) :
    Q.edgeSwap e ≠ Q.edgeSwap (Q.labels i) := by
  intro h
  have hh := Q.edgeSwap.injective h
  exact ((Q.index_none_iff e).mp he i) hh.symm

private lemma after_swap_row_none (Q : SurfaceQuad) (e : SurfaceEdge)
    (he : Q.index e = none) : ∀ j, Q.afterAdj (Q.edgeSwap e) j = 0 := by
  have h0 : Q.edgeSwap e ≠ (Q.a,Q.b) := by
    have hh := Q.swapped_not_label e he 0
    rw [Q.edgeSwap_label] at hh
    simpa [labels] using hh
  have h1 : Q.edgeSwap e ≠ (Q.b,Q.c) := by
    have hh := Q.swapped_not_label e he 1
    rw [Q.edgeSwap_label] at hh
    simpa [labels] using hh
  have h2 : Q.edgeSwap e ≠ (Q.c,Q.d) := by
    have hh := Q.swapped_not_label e he 2
    rw [Q.edgeSwap_label] at hh
    simpa [labels] using hh
  have h3 : Q.edgeSwap e ≠ (Q.a,Q.d) := by
    have hh := Q.swapped_not_label e he 3
    rw [Q.edgeSwap_label] at hh
    simpa [labels] using hh
  have h4 : Q.edgeSwap e ≠ (Q.b,Q.d) := by
    have hh := Q.swapped_not_label e he 4
    rw [Q.edgeSwap_label] at hh
    simpa [newEdge] using hh
  intro j
  simp only [afterAdj, Matrix.add_apply,
    triangleAdj_row_zero _ _ _ _ h0 h4 h3 j,
    triangleAdj_row_zero _ _ _ _ h1 h2 h4 j, add_zero]

private lemma after_swap_col_none (Q : SurfaceQuad) (e : SurfaceEdge)
    (he : Q.index e = none) : ∀ i, Q.afterAdj i (Q.edgeSwap e) = 0 := by
  have h0 : Q.edgeSwap e ≠ (Q.a,Q.b) := by
    have hh := Q.swapped_not_label e he 0
    rw [Q.edgeSwap_label] at hh
    simpa [labels] using hh
  have h1 : Q.edgeSwap e ≠ (Q.b,Q.c) := by
    have hh := Q.swapped_not_label e he 1
    rw [Q.edgeSwap_label] at hh
    simpa [labels] using hh
  have h2 : Q.edgeSwap e ≠ (Q.c,Q.d) := by
    have hh := Q.swapped_not_label e he 2
    rw [Q.edgeSwap_label] at hh
    simpa [labels] using hh
  have h3 : Q.edgeSwap e ≠ (Q.a,Q.d) := by
    have hh := Q.swapped_not_label e he 3
    rw [Q.edgeSwap_label] at hh
    simpa [labels] using hh
  have h4 : Q.edgeSwap e ≠ (Q.b,Q.d) := by
    have hh := Q.swapped_not_label e he 4
    rw [Q.edgeSwap_label] at hh
    simpa [newEdge] using hh
  intro j
  simp only [afterAdj, Matrix.add_apply,
    triangleAdj_col_zero _ _ _ _ h0 h4 h3 j,
    triangleAdj_col_zero _ _ _ _ h1 h2 h4 j, add_zero]

/-- The new two triangles, reindexed to retain the mutation label. -/
theorem afterAdj_relabel_eq_pull (Q : SurfaceQuad) :
    (fun i j => Q.afterAdj (Q.edgeSwap i) (Q.edgeSwap j)) =
      FlipPatch.pull Q.index FlipPatch.after := by
  ext i j
  cases hi : Q.index i with
  | none => simp [FlipPatch.pull, hi, Q.after_swap_row_none i hi]
  | some ki =>
      cases hj : Q.index j with
      | none => simp [FlipPatch.pull, hi, hj, Q.after_swap_col_none j hj]
      | some kj =>
          have hei := (Q.index_eq_some_iff i ki).mp hi
          have hej := (Q.index_eq_some_iff j kj).mp hj
          rw [← hei, ← hej]
          simp only [FlipPatch.pull, Q.index_label, Q.edgeSwap_label]
          have hab : Q.a ≠ Q.b := ne_of_lt Q.hab
          have hbc : Q.b ≠ Q.c := ne_of_lt Q.hbc
          have hcd : Q.c ≠ Q.d := ne_of_lt Q.hcd
          have hac : Q.a ≠ Q.c := ne_of_lt (Q.hab.trans Q.hbc)
          have hbd : Q.b ≠ Q.d := ne_of_lt (Q.hbc.trans Q.hcd)
          have had : Q.a ≠ Q.d := ne_of_lt (Q.hab.trans (Q.hbc.trans Q.hcd))
          fin_cases ki <;> fin_cases kj <;>
            simp [afterAdj, triangleAdj, labels, oldEdge, newEdge, FlipPatch.after,
              hab, hbc, hcd, hac, hbd, had, Ne.symm hab, Ne.symm hbc,
              Ne.symm hcd, Ne.symm hac, Ne.symm hbd, Ne.symm had]

/-- Outside triangle contributions are unchanged by relabelling the two diagonals. -/
lemma matrix_relabel_fixed (Q : SurfaceQuad) (M : Matrix SurfaceEdge SurfaceEdge ℤ)
    (hor : ∀ j, M Q.oldEdge j = 0) (hoc : ∀ i, M i Q.oldEdge = 0)
    (hnr : ∀ j, M Q.newEdge j = 0) (hnc : ∀ i, M i Q.newEdge = 0) :
    (fun i j => M (Q.edgeSwap i) (Q.edgeSwap j)) = M := by
  ext i j
  by_cases hio : i = Q.oldEdge
  · subst i
    simp [hor, hnr]
  · by_cases hin : i = Q.newEdge
    · subst i
      simp [hor, hnr]
    · by_cases hjo : j = Q.oldEdge
      · subst j
        simp [hoc, hnc]
      · by_cases hjn : j = Q.newEdge
        · subst j
          simp [hoc, hnc]
        · simp [edgeSwap, Equiv.swap_apply_def, hio, hin, hjo, hjn]

/-- Full principal FZ mutation for a concrete quadrilateral and its genuine
outside context, on the universal edge-label type. -/
theorem principal_mutation_context (Q : SurfaceQuad)
    (M : Matrix SurfaceEdge SurfaceEdge ℤ)
    (hor : ∀ j, M Q.oldEdge j = 0) (hoc : ∀ i, M i Q.oldEdge = 0)
    (hnr : ∀ j, M Q.newEdge j = 0) (hnc : ∀ i, M i Q.newEdge = 0) :
    FlipPatch.matrixMutation (M + Q.beforeAdj) Q.oldEdge =
      fun i j => (M + Q.afterAdj) (Q.edgeSwap i) (Q.edgeSwap j) := by
  rw [Q.beforeAdj_eq_pull]
  rw [FlipPatch.principal_flip_pull_context Q.index M Q.oldEdge Q.index_old Q.index_old_iff hor hoc]
  have hM := Q.matrix_relabel_fixed M hor hoc hnr hnc
  have hA := Q.afterAdj_relabel_eq_pull
  ext i j
  have hm := congrFun (congrFun hM i) j
  have ha := congrFun (congrFun hA i) j
  simp only [Matrix.add_apply]
  rw [hm, ha]

end SurfaceQuad
end KLL

namespace KLL
namespace SurfaceQuad

theorem principal_mutation_context_reverse (Q : SurfaceQuad)
    (M : Matrix SurfaceEdge SurfaceEdge ℤ)
    (hor : ∀ j, M Q.oldEdge j = 0) (hoc : ∀ i, M i Q.oldEdge = 0)
    (hnr : ∀ j, M Q.newEdge j = 0) (hnc : ∀ i, M i Q.newEdge = 0) :
    FlipPatch.matrixMutation (M + Q.afterAdj) Q.newEdge =
      fun i j => (M + Q.beforeAdj) (Q.edgeSwap i) (Q.edgeSwap j) := by
  have hi := FlipPatch.matrixMutation_involutive (M + Q.beforeAdj) Q.oldEdge
  rw [Q.principal_mutation_context M hor hoc hnr hnc] at hi
  rw [FlipPatch.matrixMutation_reindex Q.edgeSwap (M + Q.afterAdj) Q.oldEdge] at hi
  simp only [Q.edgeSwap_old] at hi
  ext i j
  have hh := congrFun (congrFun hi (Q.edgeSwap i)) (Q.edgeSwap j)
  simpa only [Q.edgeSwap_invol] using hh

end SurfaceQuad

namespace SurfacePatchData

/-- The actually removed diagonal of a forward or reverse geometric flip. -/
def pivot {u v : ℕ} {T T' : Triangulation u v} (P : SurfacePatchData T T') : SurfaceEdge :=
  if P.reverse then P.quad.newEdge else P.quad.oldEdge

/-- The actually inserted diagonal. -/
def replacement {u v : ℕ} {T T' : Triangulation u v} (P : SurfacePatchData T T') : SurfaceEdge :=
  if P.reverse then P.quad.oldEdge else P.quad.newEdge

/-- Every actual triangulation flip has exactly the full FZ principal
matrix mutation, with the geometric edge labels correctly transported. -/
theorem adjacency_mutation {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') :
    FlipPatch.matrixMutation T.adjacency P.pivot =
      fun i j => T'.adjacency (P.quad.edgeSwap i) (P.quad.edgeSwap j) := by
  rw [P.before_eq, P.after_eq]
  cases hr : P.reverse
  · simpa only [pivot, hr, Bool.false_eq_true, ↓reduceIte] using
      P.quad.principal_mutation_context P.outside P.old_row_zero P.old_col_zero
        P.new_row_zero P.new_col_zero
  · simpa only [pivot, hr, ↓reduceIte] using
      P.quad.principal_mutation_context_reverse P.outside P.old_row_zero P.old_col_zero
        P.new_row_zero P.new_col_zero

end SurfacePatchData
end KLL

namespace KLL
namespace SurfacePatchData

@[simp] theorem pivot_mem {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') : P.pivot ∈ T.edges := by
  simpa only [pivot] using P.old_mem

@[simp] theorem replacement_not_mem {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') : P.replacement ∉ T.edges := by
  simpa only [replacement] using P.new_not_mem

theorem pivot_ne_replacement {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') : P.pivot ≠ P.replacement := by
  intro h
  have hp := P.pivot_mem
  rw [h] at hp
  exact P.replacement_not_mem hp

@[simp] theorem swap_pivot {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') : P.quad.edgeSwap P.pivot = P.replacement := by
  cases hr : P.reverse <;> simp [pivot, replacement, hr]

@[simp] theorem swap_replacement {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') : P.quad.edgeSwap P.replacement = P.pivot := by
  cases hr : P.reverse <;> simp [pivot, replacement, hr]

lemma edgeSwap_eq {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') :
    P.quad.edgeSwap = Equiv.swap P.pivot P.replacement := by
  cases hr : P.reverse <;> simp [pivot, replacement, hr, SurfaceQuad.edgeSwap, Equiv.swap_comm]

lemma edges_change_pivot {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') :
    T'.edges = insert P.replacement (T.edges.erase P.pivot) := by
  simpa only [pivot, replacement] using P.edges_change

/-- Relabelling a flip transports exactly the actual set of geometric edges. -/
theorem mem_edges_swap_iff {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') (e : SurfaceEdge) :
    e ∈ T'.edges ↔ P.quad.edgeSwap e ∈ T.edges := by
  rw [P.edges_change_pivot]
  by_cases hp : e = P.pivot
  · subst e
    simp [P.pivot_ne_replacement, Ne.symm P.pivot_ne_replacement]
  · by_cases hn : e = P.replacement
    · subst e
      simp
    · have hs : P.quad.edgeSwap e = e := by
        rw [P.edgeSwap_eq]
        exact Equiv.swap_apply_of_ne_of_ne hp hn
      simp [hp, hn, hs]

/-- A removed edge of the same actual flip is the pivot of its matrix patch. -/
theorem eq_pivot_of_removed {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') (e : SurfaceEdge)
    (he : e ∈ T.edges) (he' : e ∉ T'.edges) : e = P.pivot := by
  by_contra hne
  apply he'
  rw [P.edges_change_pivot]
  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, he⟩)

end SurfacePatchData
end KLL

namespace KLL
namespace SurfacePatchData

/-- Actual geometric flips mutate only internal diagonals, never a
supplementary boundary column. Together with flippability of every
internal diagonal, this identifies the precise source mutation domain. -/
theorem pivot_internal {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') :
    P.pivot ∈ T.edges ∧ P.pivot.1 + 1 < P.pivot.2 ∧ P.pivot ≠ (u,v) := by
  refine ⟨P.pivot_mem, ?_, ?_⟩
  · have h₁ := P.quad.hab
    have h₂ := P.quad.hbc
    have h₃ := P.quad.hcd
    cases hr : P.reverse <;> simp only [pivot, hr, Bool.false_eq_true,
      ↓reduceIte, SurfaceQuad.oldEdge, SurfaceQuad.newEdge] <;> omega
  · intro he
    have hi := congrArg Prod.fst he
    have hj := congrArg Prod.snd he
    have h₁ := P.quad.hab
    have h₂ := P.quad.hbc
    have h₃ := P.quad.hcd
    have hl := P.lower_bound
    have hr := P.upper_bound
    cases hd : P.reverse <;> simp only [pivot, hd, Bool.false_eq_true,
      ↓reduceIte, SurfaceQuad.oldEdge, SurfaceQuad.newEdge] at hi hj <;> omega

end SurfacePatchData
end KLL
