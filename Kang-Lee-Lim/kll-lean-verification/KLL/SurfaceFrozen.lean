import KLL.SurfacePatch
import KLL.MatrixFlip

namespace KLL

/-- Finite edge carrier for the polygon with vertices `0,...,n`. -/
def surfaceEdgeCarrier (n : ℕ) : Finset SurfaceEdge :=
  (Finset.range (n + 1)).product (Finset.range (n + 1))

@[simp] theorem mem_surfaceEdgeCarrier (n : ℕ) (e : SurfaceEdge) :
    e ∈ surfaceEdgeCarrier n ↔ e.1 ≤ n ∧ e.2 ≤ n := by
  simp [surfaceEdgeCarrier, Nat.lt_succ_iff]

/-- The actual global shear functional of signed adjacency and transverse
intersection numbers; no mutation law is assumed in this definition. -/
def weightedShear (n : ℕ) (w : SurfaceEdge → ℕ)
    (M : Matrix SurfaceEdge SurfaceEdge ℤ) : SurfaceEdge → ℚ := fun j =>
  -(∑ e ∈ surfaceEdgeCarrier n, (M e j : ℚ) * (w e : ℚ)) / 2

theorem weightedShear_add (n : ℕ) (w : SurfaceEdge → ℕ)
    (M N : Matrix SurfaceEdge SurfaceEdge ℤ) :
    weightedShear n w (M + N) = weightedShear n w M + weightedShear n w N := by
  funext j
  simp only [weightedShear, Matrix.add_apply, Int.cast_add, add_mul,
    Finset.sum_add_distrib, Pi.add_apply]
  ring

theorem weightedShear_zero_col (n : ℕ) (w : SurfaceEdge → ℕ)
    (M : Matrix SurfaceEdge SurfaceEdge ℤ) (j : SurfaceEdge)
    (hj : ∀ i, M i j = 0) : weightedShear n w M j = 0 := by
  simp [weightedShear, hj]

/-- Reducing a finitely supported patch sum to its five genuine edge labels. -/
theorem weightedShear_pull (n : ℕ) (w : SurfaceEdge → ℕ)
    (labels : Fin 5 → SurfaceEdge) (φ : SurfaceEdge → Option (Fin 5))
    (hinj : Function.Injective labels)
    (hidx : ∀ e i, φ e = some i ↔ labels i = e)
    (hcarrier : ∀ i, labels i ∈ surfaceEdgeCarrier n)
    (B : Matrix (Fin 5) (Fin 5) ℤ) :
    weightedShear n w (FlipPatch.pull φ B) =
      FlipPatch.pullRow φ (FlipPatch.localFrozen B (fun i => w (labels i))) := by
  classical
  funext j
  let f : SurfaceEdge → ℚ := fun e => (FlipPatch.pull φ B e j : ℚ) * (w e : ℚ)
  have hlabels : ∀ i, φ (labels i) = some i := fun i => (hidx _ _).mpr rfl
  have hsubset : Finset.univ.image labels ⊆ surfaceEdgeCarrier n := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hcarrier i
  have hzero : ∀ e ∈ surfaceEdgeCarrier n, e ∉ Finset.univ.image labels → f e = 0 := by
    intro e he hne
    have hnone : φ e = none := by
      cases hp : φ e with
      | none => rfl
      | some i =>
          exact False.elim (hne (Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
            (hidx e i).mp hp⟩))
    simp [f, FlipPatch.pull, hnone]
  have hsum : (∑ e ∈ surfaceEdgeCarrier n, f e) = ∑ i : Fin 5, f (labels i) := by
    calc
      _ = ∑ e ∈ Finset.univ.image labels, f e := (Finset.sum_subset hsubset hzero).symm
      _ = _ := Finset.sum_image hinj.injOn
  simp only [weightedShear]
  change -(∑ e ∈ surfaceEdgeCarrier n, f e) / 2 = _
  rw [hsum]
  cases hj : φ j with
  | none => simp [f, FlipPatch.pull, FlipPatch.pullRow, hj, hlabels]
  | some b => simp [f, FlipPatch.pull, FlipPatch.pullRow, FlipPatch.localFrozen, hj, hlabels]

namespace Triangulation

def shear {u v : ℕ} (T : Triangulation u v) (σ : ℕ → Bool) : SurfaceEdge → ℚ :=
  weightedShear v (fun e => colorDist (σ e.1) (σ e.2)) T.adjacency

end Triangulation

namespace SurfaceQuad

theorem labels_mem_carrier (Q : SurfaceQuad) (n : ℕ) (hd : Q.d ≤ n) :
    ∀ i, Q.labels i ∈ surfaceEdgeCarrier n := by
  intro i
  have h₁ := Q.hab
  have h₂ := Q.hbc
  have h₃ := Q.hcd
  fin_cases i <;> simp [labels, oldEdge, mem_surfaceEdgeCarrier] <;> omega

theorem weightedShear_pull_index (Q : SurfaceQuad) (n : ℕ) (hd : Q.d ≤ n)
    (w : SurfaceEdge → ℕ) (B : Matrix (Fin 5) (Fin 5) ℤ) :
    weightedShear n w (FlipPatch.pull Q.index B) =
      FlipPatch.pullRow Q.index (FlipPatch.localFrozen B (fun i => w (Q.labels i))) :=
  weightedShear_pull n w Q.labels Q.index Q.labels_injective Q.index_eq_some_iff
    (Q.labels_mem_carrier n hd) B

theorem label_distances (Q : SurfaceQuad) (σ : ℕ → Bool) :
    (fun i => colorDist (σ (Q.labels i).1) (σ (Q.labels i).2)) =
      FlipPatch.oldDistances (σ Q.a) (σ Q.b) (σ Q.c) (σ Q.d) := by
  funext i
  fin_cases i <;> simp [labels, oldEdge, FlipPatch.oldDistances, colorDist, eq_comm] <;> rfl

end SurfaceQuad
end KLL
