import KLL.SurfaceFrozen
import KLL.SurfacePrincipal

namespace KLL
open FlipPatch

namespace SurfaceQuad

theorem weighted_before (Q : SurfaceQuad) (n : ℕ) (hd : Q.d ≤ n)
    (σ : ℕ → Bool) :
    weightedShear n (fun e => colorDist (σ e.1) (σ e.2)) Q.beforeAdj =
      pullRow Q.index (localFrozen before (oldDistances (σ Q.a) (σ Q.b) (σ Q.c) (σ Q.d))) := by
  rw [Q.beforeAdj_eq_pull, Q.weightedShear_pull_index n hd]
  rw [Q.label_distances]

theorem weighted_after_relabel (Q : SurfaceQuad) (n : ℕ) (hd : Q.d ≤ n)
    (σ : ℕ → Bool) :
    (weightedShear n (fun e => colorDist (σ e.1) (σ e.2)) Q.afterAdj) ∘ Q.edgeSwap =
      pullRow Q.index (localFrozen after (newDistances (σ Q.a) (σ Q.b) (σ Q.c) (σ Q.d))) := by
  let lab : Fin 5 → SurfaceEdge := fun i => Q.edgeSwap (Q.labels i)
  let φ : SurfaceEdge → Option (Fin 5) := fun e => Q.index (Q.edgeSwap e)
  have hinj : Function.Injective lab := Q.edgeSwap.injective.comp Q.labels_injective
  have hidx : ∀ e i, φ e = some i ↔ lab i = e := by
    intro e i
    constructor
    · intro h
      have hh := (Q.index_eq_some_iff (Q.edgeSwap e) i).mp h
      simpa [lab] using congrArg Q.edgeSwap hh
    · intro h
      apply (Q.index_eq_some_iff (Q.edgeSwap e) i).mpr
      have hh := congrArg Q.edgeSwap h
      simpa [lab] using hh
  have hcar : ∀ i, lab i ∈ surfaceEdgeCarrier n := by
    intro i
    have h1 := Q.hab
    have h2 := Q.hbc
    have h3 := Q.hcd
    change Q.edgeSwap (Q.labels i) ∈ surfaceEdgeCarrier n
    rw [Q.edgeSwap_label]
    split_ifs with hi
    · simp only [newEdge, mem_surfaceEdgeCarrier]
      omega
    · exact Q.labels_mem_carrier n hd i
  have hAfter : Q.afterAdj = pull φ after := by
    ext i j
    have h := congrFun (congrFun Q.afterAdj_relabel_eq_pull (Q.edgeSwap i)) (Q.edgeSwap j)
    simpa only [Q.edgeSwap_invol, pull, φ] using h
  have hdist : (fun i => colorDist (σ (lab i).1) (σ (lab i).2)) =
      newDistances (σ Q.a) (σ Q.b) (σ Q.c) (σ Q.d) := by
    funext i
    change colorDist (σ (Q.edgeSwap (Q.labels i)).1)
      (σ (Q.edgeSwap (Q.labels i)).2) = _
    rw [Q.edgeSwap_label]
    fin_cases i <;> simp [labels, newEdge, newDistances, colorDist, eq_comm]
  have hw := weightedShear_pull n (fun e => colorDist (σ e.1) (σ e.2))
    lab φ hinj hidx hcar after
  rw [← hAfter, hdist] at hw
  funext j
  have hj := congrFun hw (Q.edgeSwap j)
  simpa only [Function.comp_apply, pullRow, φ, Q.edgeSwap_invol] using hj

lemma row_relabel_fixed (Q : SurfaceQuad) (r : SurfaceEdge → ℚ)
    (ho : r Q.oldEdge = 0) (hn : r Q.newEdge = 0) : r ∘ Q.edgeSwap = r := by
  funext j
  by_cases hjo : j = Q.oldEdge
  · subst j; simp [Function.comp_apply, ho, hn]
  by_cases hjn : j = Q.newEdge
  · subst j; simp [Function.comp_apply, ho, hn]
  simp [Function.comp_apply, edgeSwap, Equiv.swap_apply_def, hjo, hjn]

theorem frozen_mutation_context (Q : SurfaceQuad) (n : ℕ) (hd : Q.d ≤ n)
    (σ : ℕ → Bool) (hQ : QuadrilateralColors (σ Q.a) (σ Q.b) (σ Q.c) (σ Q.d))
    (M : Matrix SurfaceEdge SurfaceEdge ℤ)
    (hor : ∀ j, M Q.oldEdge j = 0) (hoc : ∀ i, M i Q.oldEdge = 0)
    (hnr : ∀ j, M Q.newEdge j = 0) (hnc : ∀ i, M i Q.newEdge = 0) :
    frozenMutation (M+Q.beforeAdj)
        (weightedShear n (fun e => colorDist (σ e.1) (σ e.2)) (M+Q.beforeAdj)) Q.oldEdge =
      (weightedShear n (fun e => colorDist (σ e.1) (σ e.2)) (M+Q.afterAdj)) ∘ Q.edgeSwap := by
  let r := weightedShear n (fun e => colorDist (σ e.1) (σ e.2)) M
  have hro : r Q.oldEdge = 0 := weightedShear_zero_col n _ M _ hoc
  have hrn : r Q.newEdge = 0 := weightedShear_zero_col n _ M _ hnc
  have hrel := Q.row_relabel_fixed r hro hrn
  have hA :
      (weightedShear n (fun e => colorDist (σ e.1) (σ e.2)) (M+Q.afterAdj)) ∘ Q.edgeSwap =
        r + pullRow Q.index (localFrozen after
          (newDistances (σ Q.a) (σ Q.b) (σ Q.c) (σ Q.d))) := by
    rw [weightedShear_add]
    funext j
    have hrj := congrFun hrel j
    have haj := congrFun (Q.weighted_after_relabel n hd σ) j
    exact congrArg₂ (·+·) hrj haj
  rw [hA, weightedShear_add, Q.weighted_before n hd σ, Q.beforeAdj_eq_pull]
  exact frozen_flip_pull_context Q.index M r Q.oldEdge Q.index_old Q.index_old_iff
    hor hro (σ Q.a) (σ Q.b) (σ Q.c) (σ Q.d) hQ

theorem frozen_mutation_context_reverse (Q : SurfaceQuad) (n : ℕ) (hd : Q.d ≤ n)
    (σ : ℕ → Bool) (hQ : QuadrilateralColors (σ Q.a) (σ Q.b) (σ Q.c) (σ Q.d))
    (M : Matrix SurfaceEdge SurfaceEdge ℤ)
    (hor : ∀ j, M Q.oldEdge j = 0) (hoc : ∀ i, M i Q.oldEdge = 0)
    (hnr : ∀ j, M Q.newEdge j = 0) (hnc : ∀ i, M i Q.newEdge = 0) :
    frozenMutation (M+Q.afterAdj)
        (weightedShear n (fun e => colorDist (σ e.1) (σ e.2)) (M+Q.afterAdj)) Q.newEdge =
      (weightedShear n (fun e => colorDist (σ e.1) (σ e.2)) (M+Q.beforeAdj)) ∘ Q.edgeSwap := by
  have hi := frozenMutation_involutive (M+Q.beforeAdj)
    (weightedShear n (fun e => colorDist (σ e.1) (σ e.2)) (M+Q.beforeAdj)) Q.oldEdge
  rw [Q.principal_mutation_context M hor hoc hnr hnc,
    Q.frozen_mutation_context n hd σ hQ M hor hoc hnr hnc] at hi
  rw [frozenMutation_reindex] at hi
  simp only [Q.edgeSwap_old] at hi
  funext j
  have hh := congrFun hi (Q.edgeSwap j)
  simpa only [Function.comp_apply, Q.edgeSwap_invol] using hh

end SurfaceQuad

namespace FlipPatch
theorem new_diagonal_shear (a b c d : Bool) :
    localFrozen after (newDistances a b c d) 4 = -(quadShear a b c d : ℚ) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [localFrozen, newDistances, after, colorDist, quadShear,
      quadFirst, quadSecond, Fin.sum_univ_succ]
end FlipPatch

namespace SurfacePatchData

theorem pivot_shear {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') (σ : ℕ → Bool) :
    T.shear σ P.pivot = ((if P.reverse then
      -quadShear (σ P.quad.a) (σ P.quad.b) (σ P.quad.c) (σ P.quad.d)
      else quadShear (σ P.quad.a) (σ P.quad.b) (σ P.quad.c) (σ P.quad.d)) : ℤ) := by
  have hro := weightedShear_zero_col v (fun e => colorDist (σ e.1) (σ e.2))
    P.outside P.quad.oldEdge P.old_col_zero
  have hrn := weightedShear_zero_col v (fun e => colorDist (σ e.1) (σ e.2))
    P.outside P.quad.newEdge P.new_col_zero
  unfold Triangulation.shear
  rw [P.before_eq, weightedShear_add]
  cases hr : P.reverse
  · simp only [pivot, hr, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, hro, zero_add]
    rw [P.quad.weighted_before v P.upper_bound σ]
    simp [pullRow, old_diagonal_shear]
  · simp only [pivot, hr, ↓reduceIte, Pi.add_apply, hrn, zero_add]
    have hj := congrFun (P.quad.weighted_after_relabel v P.upper_bound σ) P.quad.oldEdge
    simpa [Function.comp_apply, pullRow, new_diagonal_shear] using hj

theorem shear_mutation {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') (σ : ℕ → Bool)
    (hQ : QuadrilateralColors (σ P.quad.a) (σ P.quad.b) (σ P.quad.c) (σ P.quad.d)) :
    frozenMutation T.adjacency (T.shear σ) P.pivot =
      (T'.shear σ) ∘ P.quad.edgeSwap := by
  unfold Triangulation.shear
  rw [P.before_eq, P.after_eq]
  cases hr : P.reverse
  · simpa only [pivot, hr, Bool.false_eq_true, ↓reduceIte] using
      P.quad.frozen_mutation_context v P.upper_bound σ hQ P.outside
        P.old_row_zero P.old_col_zero P.new_row_zero P.new_col_zero
  · simpa only [pivot, hr, ↓reduceIte] using
      P.quad.frozen_mutation_context_reverse v P.upper_bound σ hQ P.outside
        P.old_row_zero P.old_col_zero P.new_row_zero P.new_col_zero

end SurfacePatchData
end KLL
