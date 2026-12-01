import KLL.SurfaceMatrix

namespace KLL

/-- Every actual flip is one concrete quadrilateral patch plus the same
outside triangle contributions. The outside matrix has no incidence at
either diagonal. This record is constructed below by induction on `Flip`;
it is not a hypothesis on the triangulation. -/
structure SurfacePatchData {u v : ℕ} (T T' : Triangulation u v) where
  quad : SurfaceQuad
  reverse : Bool
  outside : Matrix SurfaceEdge SurfaceEdge ℤ
  lower_bound : u ≤ quad.a
  upper_bound : quad.d ≤ v
  old_row_zero : ∀ j, outside quad.oldEdge j = 0
  old_col_zero : ∀ i, outside i quad.oldEdge = 0
  new_row_zero : ∀ j, outside quad.newEdge j = 0
  new_col_zero : ∀ i, outside i quad.newEdge = 0
  before_eq : T.adjacency = outside + (if reverse then quad.afterAdj else quad.beforeAdj)
  after_eq : T'.adjacency = outside + (if reverse then quad.beforeAdj else quad.afterAdj)
  old_mem : (if reverse then quad.newEdge else quad.oldEdge) ∈ T.edges
  new_not_mem : (if reverse then quad.oldEdge else quad.newEdge) ∉ T.edges
  edges_change : T'.edges = insert (if reverse then quad.oldEdge else quad.newEdge)
    (T.edges.erase (if reverse then quad.newEdge else quad.oldEdge))

namespace SurfaceQuad

theorem diagonal_bounds (Q : SurfaceQuad) {u v : ℕ}
    (hu : u ≤ Q.a) (hv : Q.d ≤ v) (e : SurfaceEdge)
    (he : e = Q.oldEdge ∨ e = Q.newEdge) :
    u ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ v ∧ (u < e.1 ∨ e.2 < v) := by
  have h₁ := Q.hab
  have h₂ := Q.hbc
  have h₃ := Q.hcd
  rcases he with rfl | rfl <;> simp only [oldEdge, newEdge, Prod.fst, Prod.snd] <;> omega

end SurfaceQuad

namespace SurfacePatchData

private theorem replace_reverse (E F : Finset SurfaceEdge) (old new : SurfaceEdge)
    (hold : old ∈ E) (hnew : new ∉ E) (hne : old ≠ new)
    (hF : F = insert new (E.erase old)) : E = insert old (F.erase new) := by
  rw [hF]
  ext e
  by_cases heold : e = old
  · subst e
    simp [hold]
  · by_cases henew : e = new
    · subst e
      simp [hnew, hne.symm]
    · simp [heold, henew]

private theorem replace_context_left (E E' F : Finset SurfaceEdge)
    (root old new : SurfaceEdge) (hroot : old ≠ root) (hF : old ∉ F)
    (hE : E' = insert new (E.erase old)) :
    insert root (E' ∪ F) = insert new ((insert root (E ∪ F)).erase old) := by
  rw [hE]
  ext e
  by_cases he : e = old
  · subst e
    simp [hroot, hF]
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
    tauto

private theorem replace_context_right (E E' F : Finset SurfaceEdge)
    (root old new : SurfaceEdge) (hroot : old ≠ root) (hF : old ∉ F)
    (hE : E' = insert new (E.erase old)) :
    insert root (F ∪ E') = insert new ((insert root (F ∪ E)).erase old) := by
  rw [hE]
  ext e
  by_cases he : e = old
  · subst e
    simp [hroot, hF]
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
    tauto

private theorem replace_rotation (A B C : Finset SurfaceEdge)
    (root old new : SurfaceEdge) (hroot : old ≠ root)
    (hA : old ∉ A) (hB : old ∉ B) (hC : old ∉ C) :
    insert root (A ∪ insert new (B ∪ C)) =
      insert new ((insert root (insert old (A ∪ B) ∪ C)).erase old) := by
  ext e
  by_cases he : e = old
  · subst e
    simp [hroot, hA, hB, hC]
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
    tauto

def symm {u v : ℕ} {T T' : Triangulation u v} (P : SurfacePatchData T T') :
    SurfacePatchData T' T where
  quad := P.quad
  reverse := !P.reverse
  outside := P.outside
  lower_bound := P.lower_bound
  upper_bound := P.upper_bound
  old_row_zero := P.old_row_zero
  old_col_zero := P.old_col_zero
  new_row_zero := P.new_row_zero
  new_col_zero := P.new_col_zero
  before_eq := by
    have h := P.after_eq
    cases hr : P.reverse <;> simpa [hr] using h
  after_eq := by
    have h := P.before_eq
    cases hr : P.reverse <;> simpa [hr] using h
  old_mem := by
    have h : (if P.reverse then P.quad.oldEdge else P.quad.newEdge) ∈ T'.edges := by
      rw [P.edges_change]
      exact Finset.mem_insert_self _ _
    cases hr : P.reverse <;> simpa [hr] using h
  new_not_mem := by
    have hne : (if P.reverse then P.quad.newEdge else P.quad.oldEdge) ≠
        (if P.reverse then P.quad.oldEdge else P.quad.newEdge) := by
      cases hr : P.reverse
      · simpa [hr] using P.quad.old_ne_new
      · simpa [hr] using P.quad.old_ne_new.symm
    have h : (if P.reverse then P.quad.newEdge else P.quad.oldEdge) ∉ T'.edges := by
      rw [P.edges_change]
      simp [hne]
    cases hr : P.reverse <;> simpa [hr] using h
  edges_change := by
    have hne : (if P.reverse then P.quad.newEdge else P.quad.oldEdge) ≠
        (if P.reverse then P.quad.oldEdge else P.quad.newEdge) := by
      cases hr : P.reverse
      · simpa [hr] using P.quad.old_ne_new
      · simpa [hr] using P.quad.old_ne_new.symm
    have h := replace_reverse T.edges T'.edges _ _ P.old_mem P.new_not_mem hne P.edges_change
    cases hr : P.reverse <;> simpa [hr] using h

def left_context {u v w : ℕ} (huw : u < w) (hwv : w < v)
    {A A' : Triangulation u w} (P : SurfacePatchData A A')
    (B : Triangulation w v) :
    SurfacePatchData (.split w huw hwv A B) (.split w huw hwv A' B) := by
  let M := triangleAdj u w v + P.outside + B.adjacency
  have hdiag : ∀ e, e = P.quad.oldEdge ∨ e = P.quad.newEdge →
      u ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ w ∧ (u < e.1 ∨ e.2 < w) :=
    fun e he => P.quad.diagonal_bounds P.lower_bound P.upper_bound e he
  have htri : ∀ e, e = P.quad.oldEdge ∨ e = P.quad.newEdge →
      e ≠ (u,w) ∧ e ≠ (w,v) ∧ e ≠ (u,v) := by
    intro e he
    have hb := hdiag e he
    rcases e with ⟨i,j⟩
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h <;> omega
  have hB : ∀ e, e = P.quad.oldEdge ∨ e = P.quad.newEdge → e ∉ B.edges := by
    intro e he hmem
    have h₁ := hdiag e he
    rcases e with ⟨i,j⟩
    have h₂ := B.mem_edges_bounds hmem
    simp only [Prod.fst, Prod.snd] at h₁
    omega
  have hmrow : ∀ e, e = P.quad.oldEdge ∨ e = P.quad.newEdge →
      (∀ j, P.outside e j = 0) → ∀ j, M e j = 0 := by
    intro e he hp j
    rcases htri e he with ⟨h₁,h₂,h₃⟩
    simp only [M, Matrix.add_apply, triangleAdj_row_zero u w v e h₁ h₂ h₃ j,
      hp j, B.adjacency_row_zero_of_not_mem e (hB e he) j, add_zero]
  have hmcol : ∀ e, e = P.quad.oldEdge ∨ e = P.quad.newEdge →
      (∀ i, P.outside i e = 0) → ∀ i, M i e = 0 := by
    intro e he hp i
    rcases htri e he with ⟨h₁,h₂,h₃⟩
    simp only [M, Matrix.add_apply, triangleAdj_col_zero u w v e h₁ h₂ h₃ i,
      hp i, B.adjacency_col_zero_of_not_mem e (hB e he) i, add_zero]
  refine ⟨P.quad, P.reverse, M, P.lower_bound, P.upper_bound.trans (Nat.le_of_lt hwv),
    hmrow _ (Or.inl rfl) P.old_row_zero,
    hmcol _ (Or.inl rfl) P.old_col_zero,
    hmrow _ (Or.inr rfl) P.new_row_zero,
    hmcol _ (Or.inr rfl) P.new_col_zero, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Triangulation.adjacency, P.before_eq, M]
    abel
  · simp only [Triangulation.adjacency, P.after_eq, M]
    abel
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ P.old_mem)
  · intro hmem
    have he : (if P.reverse then P.quad.oldEdge else P.quad.newEdge) = P.quad.oldEdge ∨
        (if P.reverse then P.quad.oldEdge else P.quad.newEdge) = P.quad.newEdge := by
      cases P.reverse <;> simp
    simp only [Triangulation.edges, Finset.mem_insert, Finset.mem_union] at hmem
    rcases hmem with hmem | hmem | hmem
    · exact (htri _ he).2.2 hmem
    · exact P.new_not_mem hmem
    · exact hB _ he hmem
  · have he : (if P.reverse then P.quad.newEdge else P.quad.oldEdge) = P.quad.oldEdge ∨
        (if P.reverse then P.quad.newEdge else P.quad.oldEdge) = P.quad.newEdge := by
      cases P.reverse <;> simp
    exact replace_context_left A.edges A'.edges B.edges _ _ _
      (htri _ he).2.2 (hB _ he) P.edges_change

def right_context {u v w : ℕ} (huw : u < w) (hwv : w < v)
    (A : Triangulation u w) {B B' : Triangulation w v}
    (P : SurfacePatchData B B') :
    SurfacePatchData (.split w huw hwv A B) (.split w huw hwv A B') := by
  let M := triangleAdj u w v + A.adjacency + P.outside
  have hdiag : ∀ e, e = P.quad.oldEdge ∨ e = P.quad.newEdge →
      w ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ v ∧ (w < e.1 ∨ e.2 < v) :=
    fun e he => P.quad.diagonal_bounds P.lower_bound P.upper_bound e he
  have htri : ∀ e, e = P.quad.oldEdge ∨ e = P.quad.newEdge →
      e ≠ (u,w) ∧ e ≠ (w,v) ∧ e ≠ (u,v) := by
    intro e he
    have hb := hdiag e he
    rcases e with ⟨i,j⟩
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h <;> omega
  have hA : ∀ e, e = P.quad.oldEdge ∨ e = P.quad.newEdge → e ∉ A.edges := by
    intro e he hmem
    have h₁ := hdiag e he
    rcases e with ⟨i,j⟩
    have h₂ := A.mem_edges_bounds hmem
    simp only [Prod.fst, Prod.snd] at h₁
    omega
  have hmrow : ∀ e, e = P.quad.oldEdge ∨ e = P.quad.newEdge →
      (∀ j, P.outside e j = 0) → ∀ j, M e j = 0 := by
    intro e he hp j
    rcases htri e he with ⟨h₁,h₂,h₃⟩
    simp only [M, Matrix.add_apply, triangleAdj_row_zero u w v e h₁ h₂ h₃ j,
      hp j, A.adjacency_row_zero_of_not_mem e (hA e he) j, add_zero]
  have hmcol : ∀ e, e = P.quad.oldEdge ∨ e = P.quad.newEdge →
      (∀ i, P.outside i e = 0) → ∀ i, M i e = 0 := by
    intro e he hp i
    rcases htri e he with ⟨h₁,h₂,h₃⟩
    simp only [M, Matrix.add_apply, triangleAdj_col_zero u w v e h₁ h₂ h₃ i,
      hp i, A.adjacency_col_zero_of_not_mem e (hA e he) i, add_zero]
  refine ⟨P.quad, P.reverse, M, (Nat.le_of_lt huw).trans P.lower_bound, P.upper_bound,
    hmrow _ (Or.inl rfl) P.old_row_zero,
    hmcol _ (Or.inl rfl) P.old_col_zero,
    hmrow _ (Or.inr rfl) P.new_row_zero,
    hmcol _ (Or.inr rfl) P.new_col_zero, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Triangulation.adjacency, P.before_eq, M]
    abel
  · simp only [Triangulation.adjacency, P.after_eq, M]
    abel
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ P.old_mem)
  · intro hmem
    have he : (if P.reverse then P.quad.oldEdge else P.quad.newEdge) = P.quad.oldEdge ∨
        (if P.reverse then P.quad.oldEdge else P.quad.newEdge) = P.quad.newEdge := by
      cases P.reverse <;> simp
    simp only [Triangulation.edges, Finset.mem_insert, Finset.mem_union] at hmem
    rcases hmem with hmem | hmem | hmem
    · exact (htri _ he).2.2 hmem
    · exact hA _ he hmem
    · exact P.new_not_mem hmem
  · have he : (if P.reverse then P.quad.newEdge else P.quad.oldEdge) = P.quad.oldEdge ∨
        (if P.reverse then P.quad.newEdge else P.quad.oldEdge) = P.quad.newEdge := by
      cases P.reverse <;> simp
    exact replace_context_right B.edges B'.edges A.edges _ _ _
      (htri _ he).2.2 (hA _ he) P.edges_change

def rotate {u w x v : ℕ} (huw : u < w) (hwx : w < x) (hxv : x < v)
    (A : Triangulation u w) (B : Triangulation w x) (C : Triangulation x v) :
    SurfacePatchData (.split x (by omega) hxv (.split w huw hwx A B) C)
      (.split w huw (by omega) A (.split x hwx hxv B C)) := by
  let Q : SurfaceQuad := ⟨u,w,x,v,huw,hwx,hxv⟩
  let M := A.adjacency + B.adjacency + C.adjacency
  have hA : ∀ e, e = Q.oldEdge ∨ e = Q.newEdge → e ∉ A.edges := by
    intro e he hmem
    rcases he with rfl | rfl <;>
      have hb := A.mem_edges_bounds hmem <;>
      simp only [Q, SurfaceQuad.oldEdge, SurfaceQuad.newEdge, Prod.fst, Prod.snd] at hb <;>
      omega
  have hB : ∀ e, e = Q.oldEdge ∨ e = Q.newEdge → e ∉ B.edges := by
    intro e he hmem
    rcases he with rfl | rfl <;>
      have hb := B.mem_edges_bounds hmem <;>
      simp only [Q, SurfaceQuad.oldEdge, SurfaceQuad.newEdge, Prod.fst, Prod.snd] at hb <;>
      omega
  have hC : ∀ e, e = Q.oldEdge ∨ e = Q.newEdge → e ∉ C.edges := by
    intro e he hmem
    rcases he with rfl | rfl <;>
      have hb := C.mem_edges_bounds hmem <;>
      simp only [Q, SurfaceQuad.oldEdge, SurfaceQuad.newEdge, Prod.fst, Prod.snd] at hb <;>
      omega
  have hmrow : ∀ e, e = Q.oldEdge ∨ e = Q.newEdge → ∀ j, M e j = 0 := by
    intro e he j
    simp only [M, Matrix.add_apply, A.adjacency_row_zero_of_not_mem e (hA e he) j,
      B.adjacency_row_zero_of_not_mem e (hB e he) j,
      C.adjacency_row_zero_of_not_mem e (hC e he) j, add_zero]
  have hmcol : ∀ e, e = Q.oldEdge ∨ e = Q.newEdge → ∀ i, M i e = 0 := by
    intro e he i
    simp only [M, Matrix.add_apply, A.adjacency_col_zero_of_not_mem e (hA e he) i,
      B.adjacency_col_zero_of_not_mem e (hB e he) i,
      C.adjacency_col_zero_of_not_mem e (hC e he) i, add_zero]
  refine ⟨Q, false, M, by simp [Q], by simp [Q],
    hmrow _ (Or.inl rfl), hmcol _ (Or.inl rfl),
    hmrow _ (Or.inr rfl), hmcol _ (Or.inr rfl), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Triangulation.adjacency, Bool.false_eq_true, ↓reduceIte,
      Q, SurfaceQuad.beforeAdj, M]
    abel
  · simp only [Triangulation.adjacency, Bool.false_eq_true, ↓reduceIte,
      Q, SurfaceQuad.afterAdj, M]
    abel
  · simp [Q, SurfaceQuad.oldEdge, Triangulation.edges]
  · change Q.newEdge ∉ (Triangulation.split x (by omega) hxv (.split w huw hwx A B) C).edges
    have hnu : Q.newEdge ≠ (u,v) := by
      intro h
      have hh := congrArg Prod.fst h
      change w = u at hh
      omega
    have hno : Q.newEdge ≠ (u,x) := by
      intro h
      have hh := congrArg Prod.fst h
      change w = u at hh
      omega
    simp [Triangulation.edges, hnu, hno, hA _ (Or.inr rfl), hB _ (Or.inr rfl),
      hC _ (Or.inr rfl)]
  · have ho : Q.oldEdge ≠ (u,v) := by
      intro h
      have hh := congrArg Prod.snd h
      change x = v at hh
      omega
    exact replace_rotation A.edges B.edges C.edges (u,v) Q.oldEdge Q.newEdge ho
      (hA _ (Or.inl rfl)) (hB _ (Or.inl rfl)) (hC _ (Or.inl rfl))

end SurfacePatchData

namespace Triangulation

/-- Full global patch decomposition for EVERY actual diagonal flip. -/
theorem Flip.exists_surfacePatch {u v : ℕ} {T T' : Triangulation u v}
    (h : Flip T T') : Nonempty (SurfacePatchData T T') := by
  induction h with
  | rotate huw hwx hxv A B C => exact ⟨SurfacePatchData.rotate huw hwx hxv A B C⟩
  | symm h ih => exact ⟨ih.some.symm⟩
  | left_context huw hwv h B ih => exact ⟨ih.some.left_context huw hwv B⟩
  | right_context huw hwv A h ih => exact ⟨SurfacePatchData.right_context huw hwv A ih.some⟩

end Triangulation
end KLL
