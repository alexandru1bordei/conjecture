import KLL.Exchange

/-!
# Local Fomin--Zelevinsky principal and frozen matrix mutation

The five labels are the four cyclic sides AB, BC, CD, DA and the mutable
old diagonal AC (relabelled BD after the flip). Arbitrary outside matrix
entries are retained, provided the old diagonal belongs only to its two
incident triangles.
-/
namespace KLL
namespace FlipPatch

/-- The max-positive-parts form of Fomin--Zelevinsky matrix mutation. -/
def matrixMutation {ι : Type*} [DecidableEq ι] (B : Matrix ι ι ℤ) (k : ι) :
    Matrix ι ι ℤ := fun i j =>
  if i = k ∨ j = k then -B i j else
    B i j + max (B i k) 0 * max (B k j) 0 - max (-B i k) 0 * max (-B k j) 0

theorem matrixMutation_involutive {ι : Type*} [DecidableEq ι]
    (B : Matrix ι ι ℤ) (k : ι) : matrixMutation (matrixMutation B k) k = B := by
  ext i j
  by_cases hi : i = k
  · subst i
    simp [matrixMutation]
  · by_cases hj : j = k
    · subst j
      simp [matrixMutation]
    · simp [matrixMutation, hi, hj]

/-- Mutation is independent of the names chosen for the arc labels. -/
theorem matrixMutation_reindex {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (B : Matrix κ κ ℤ) (k : ι) :
    matrixMutation (fun i j => B (e i) (e j)) k =
      fun i j => matrixMutation B (e k) (e i) (e j) := by
  ext i j
  simp [matrixMutation]

/-- Signed adjacency of ABC and ACD, using clockwise orientation. -/
def before : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, -1, 0, 0, 1;
     1, 0, 0, 0, -1;
     0, 0, 0, -1, 1;
     0, 0, 1, 0, -1;
     -1, 1, -1, 1, 0]

/-- Signed adjacency of ABD and BCD after replacing AC by BD. -/
def after : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, 0, 1, -1;
     0, 0, -1, 0, 1;
     0, 1, 0, 0, -1;
     -1, 0, 0, 0, 1;
     1, -1, 1, -1, 0]

/-- The principal local flip is exactly FZ matrix mutation. -/
theorem principal_flip : matrixMutation before 4 = after := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [matrixMutation, before, after]

/-- Matrix entries away from the two triangles can be arbitrary. -/
theorem matrixMutation_add_context {ι : Type*} [DecidableEq ι]
    (M B : Matrix ι ι ℤ) (k : ι)
    (hr : ∀ j, M k j = 0) (hc : ∀ i, M i k = 0) :
    matrixMutation (M + B) k = M + matrixMutation B k := by
  ext i j
  by_cases hi : i = k
  · subst i
    simp [matrixMutation, hr]
  · by_cases hj : j = k
    · subst j
      simp [matrixMutation, hc]
    · simp [matrixMutation, hi, hj, hc, hr]
      ring

/-- Extend a local patch by zero on all labels outside the quadrilateral. -/
def lift {ι : Type*} (B : Matrix (Fin 5) (Fin 5) ℤ) :
    Matrix (Fin 5 ⊕ ι) (Fin 5 ⊕ ι) ℤ
  | .inl i, .inl j => B i j
  | _, _ => 0

theorem principal_flip_lift {ι : Type*} [DecidableEq ι] :
    matrixMutation (lift (ι := ι) before) (.inl 4) = lift after := by
  ext i j
  cases i with
  | inl i =>
      cases j with
      | inl j => simpa [matrixMutation, lift] using congrFun (congrFun principal_flip i) j
      | inr j => simp [matrixMutation, lift]
  | inr i =>
      cases j with
      | inl j => simp [matrixMutation, lift]
      | inr j => simp [matrixMutation, lift]

/-- Full principal mutation, with an unrestricted outside context. -/
theorem principal_flip_with_context {ι : Type*} [DecidableEq ι]
    (M : Matrix (Fin 5 ⊕ ι) (Fin 5 ⊕ ι) ℤ)
    (hr : ∀ j, M (.inl 4) j = 0) (hc : ∀ i, M i (.inl 4) = 0) :
    matrixMutation (M + lift before) (.inl 4) = M + lift after := by
  rw [matrixMutation_add_context M _ _ hr hc, principal_flip_lift]

/-- Pull a local patch to arbitrary labels, assigning zero outside the patch. -/
def pull {ι : Type*} (φ : ι → Option (Fin 5)) (B : Matrix (Fin 5) (Fin 5) ℤ) :
    Matrix ι ι ℤ := fun i j =>
  match φ i, φ j with
  | some a, some b => B a b
  | _, _ => 0

theorem matrixMutation_pull {ι : Type*} [DecidableEq ι]
    (φ : ι → Option (Fin 5)) (B : Matrix (Fin 5) (Fin 5) ℤ) (k : ι)
    (hk : φ k = some 4) (hu : ∀ i, φ i = some 4 ↔ i = k) :
    matrixMutation (pull φ B) k = pull φ (matrixMutation B 4) := by
  ext i j
  cases hi : φ i with
  | none =>
      have hik : i ≠ k := by intro h; subst i; simp [hk] at hi
      cases hj : φ j with
      | none => simp [matrixMutation, pull, hi, hj, hik, hk]
      | some b =>
          by_cases hjk : j = k <;> simp [matrixMutation, pull, hi, hj, hik, hjk, hk]
  | some a =>
      have hik : i = k ↔ a = 4 := by rw [← hu i, hi]; simp
      cases hj : φ j with
      | none =>
          have hjk : j ≠ k := by intro h; subst j; simp [hk] at hj
          by_cases hik' : i = k <;> simp [matrixMutation, pull, hi, hj, hik', hjk, hk]
      | some b =>
          have hjk : j = k ↔ b = 4 := by rw [← hu j, hj]; simp
          simp [matrixMutation, pull, hi, hj, hk, hik, hjk]

theorem principal_flip_pull {ι : Type*} [DecidableEq ι]
    (φ : ι → Option (Fin 5)) (k : ι)
    (hk : φ k = some 4) (hu : ∀ i, φ i = some 4 ↔ i = k) :
    matrixMutation (pull φ before) k = pull φ after := by
  rw [matrixMutation_pull φ before k hk hu, principal_flip]

theorem principal_flip_pull_context {ι : Type*} [DecidableEq ι]
    (φ : ι → Option (Fin 5)) (M : Matrix ι ι ℤ) (k : ι)
    (hk : φ k = some 4) (hu : ∀ i, φ i = some 4 ↔ i = k)
    (hr : ∀ j, M k j = 0) (hc : ∀ i, M i k = 0) :
    matrixMutation (M + pull φ before) k = M + pull φ after := by
  rw [matrixMutation_add_context M _ _ hr hc, principal_flip_pull φ k hk hu]

/-- Crossing numbers of the four sides and the old diagonal. -/
def oldDistances (a b c d : Bool) : Fin 5 → ℕ :=
  ![colorDist a b, colorDist b c, colorDist c d, colorDist d a, colorDist a c]

/-- Crossing numbers of the four sides and the new diagonal. -/
def newDistances (a b c d : Bool) : Fin 5 → ℕ :=
  ![colorDist a b, colorDist b c, colorDist c d, colorDist d a, colorDist b d]

/-- Local shear contribution from signed adjacency and transverse measure.
Half-integers are allowed locally; the full shear is integral. -/
def localFrozen (B : Matrix (Fin 5) (Fin 5) ℤ) (d : Fin 5 → ℕ) : Fin 5 → ℚ :=
  fun j => -(∑ i, (B i j : ℚ) * (d i : ℚ)) / 2

/-- FZ mutation of a frozen row. -/
def frozenMutation {ι : Type*} [DecidableEq ι] (B : Matrix ι ι ℤ)
    (s : ι → ℚ) (k : ι) : ι → ℚ := fun j =>
  if j = k then -s j else
    s j + max (s k) 0 * max (B k j : ℚ) 0 - max (-s k) 0 * max (-B k j : ℚ) 0

theorem frozenMutation_involutive {ι : Type*} [DecidableEq ι]
    (B : Matrix ι ι ℤ) (s : ι → ℚ) (k : ι) :
    frozenMutation (matrixMutation B k) (frozenMutation B s k) k = s := by
  ext j
  by_cases hj : j = k
  · subst j
    simp [frozenMutation]
  · simp [frozenMutation, matrixMutation, hj]

theorem frozenMutation_reindex {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (B : Matrix κ κ ℤ) (s : κ → ℚ) (k : ι) :
    frozenMutation (fun i j => B (e i) (e j)) (s ∘ e) k =
      frozenMutation B s (e k) ∘ e := by
  ext j
  simp [frozenMutation]

def pullRow {ι : Type*} (φ : ι → Option (Fin 5)) (s : Fin 5 → ℚ) : ι → ℚ :=
  fun i => match φ i with
  | some a => s a
  | none => 0

theorem frozenMutation_pull {ι : Type*} [DecidableEq ι]
    (φ : ι → Option (Fin 5)) (B : Matrix (Fin 5) (Fin 5) ℤ)
    (s : Fin 5 → ℚ) (k : ι)
    (hk : φ k = some 4) (hu : ∀ i, φ i = some 4 ↔ i = k) :
    frozenMutation (pull φ B) (pullRow φ s) k = pullRow φ (frozenMutation B s 4) := by
  ext j
  cases hj : φ j with
  | none =>
      have hjk : j ≠ k := by intro h; subst j; simp [hk] at hj
      simp [frozenMutation, pullRow, pull, hj, hk, hjk]
  | some b =>
      have hjk : j = k ↔ b = 4 := by rw [← hu j, hj]; simp
      simp [frozenMutation, pullRow, pull, hj, hk, hjk]

theorem frozenMutation_matrix_context {ι : Type*} [DecidableEq ι]
    (M B : Matrix ι ι ℤ) (s : ι → ℚ) (k : ι) (hr : ∀ j, M k j = 0) :
    frozenMutation (M + B) s k = frozenMutation B s k := by
  ext j
  simp [frozenMutation, hr]

/-- The local signed-adjacency formula has exactly the S/Z shear at AC. -/
theorem old_diagonal_shear (a b c d : Bool) :
    localFrozen before (oldDistances a b c d) 4 = (quadShear a b c d : ℚ) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [localFrozen, oldDistances, before, colorDist, quadShear,
      quadFirst, quadSecond, Fin.sum_univ_succ]

/-- The entire frozen local row obeys FZ mutation for every cyclic chord coloring. -/
theorem frozen_flip (a b c d : Bool) (h : QuadrilateralColors a b c d) :
    frozenMutation before (localFrozen before (oldDistances a b c d)) 4 =
      localFrozen after (newDistances a b c d) := by
  ext j
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [QuadrilateralColors] at h <;> fin_cases j <;>
    norm_num [frozenMutation, localFrozen, oldDistances, newDistances, before,
      after, colorDist, Fin.sum_univ_succ]

/-- Adding arbitrary contributions from triangles outside the flip is harmless. -/
theorem frozenMutation_add_context {ι : Type*} [DecidableEq ι]
    (B : Matrix ι ι ℤ) (r s : ι → ℚ) (k : ι) (hr : r k = 0) :
    frozenMutation B (r + s) k = r + frozenMutation B s k := by
  ext j
  by_cases hj : j = k
  · subst j
    simp [frozenMutation, hr]
  · simp [frozenMutation, hj, hr]
    ring

theorem frozen_flip_pull {ι : Type*} [DecidableEq ι]
    (φ : ι → Option (Fin 5)) (k : ι)
    (hk : φ k = some 4) (hu : ∀ i, φ i = some 4 ↔ i = k)
    (a b c d : Bool) (h : QuadrilateralColors a b c d) :
    frozenMutation (pull φ before)
        (pullRow φ (localFrozen before (oldDistances a b c d))) k =
      pullRow φ (localFrozen after (newDistances a b c d)) := by
  rw [frozenMutation_pull φ before _ k hk hu, frozen_flip a b c d h]

theorem frozen_flip_pull_context {ι : Type*} [DecidableEq ι]
    (φ : ι → Option (Fin 5)) (M : Matrix ι ι ℤ) (r : ι → ℚ) (k : ι)
    (hk : φ k = some 4) (hu : ∀ i, φ i = some 4 ↔ i = k)
    (hr : ∀ j, M k j = 0) (hrk : r k = 0)
    (a b c d : Bool) (h : QuadrilateralColors a b c d) :
    frozenMutation (M + pull φ before)
        (r + pullRow φ (localFrozen before (oldDistances a b c d))) k =
      r + pullRow φ (localFrozen after (newDistances a b c d)) := by
  rw [frozenMutation_matrix_context M _ _ k hr,
    frozenMutation_add_context _ r _ k hrk, frozen_flip_pull φ k hk hu a b c d h]

end FlipPatch
end KLL
