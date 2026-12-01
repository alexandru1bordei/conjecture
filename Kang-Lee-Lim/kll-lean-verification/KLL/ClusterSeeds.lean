import KLL.MatrixFlip
import KLL.Plucker
import KLL.SurfacePrincipal
import KLL.SurfaceFrozenMutation

/-!
# Actual one-frozen-variable specialized cluster exchanges

Products are taken over the finite set of current polygon edges. Boundary
variables have value one, so retaining those factors agrees with deleting
boundary frozen rows from the original exchange matrix.
-/
namespace KLL
noncomputable section
open Polynomial

/-- Positive monomial in the Fomin--Zelevinsky exchange column. -/
def clusterPositiveMonomial {ι : Type*} (S : Finset ι) (B : Matrix ι ι ℤ)
    (x : ι → ℝ) (k : ι) : ℝ := ∏ i ∈ S, x i ^ (B i k).toNat

/-- Negative monomial in the same exchange column. -/
def clusterNegativeMonomial {ι : Type*} (S : Finset ι) (B : Matrix ι ι ℤ)
    (x : ι → ℝ) (k : ι) : ℝ := ∏ i ∈ S, x i ^ (-B i k).toNat

/-- The exchange value with exactly one frozen variable, specialized to q. -/
def clusterExchangeValue {ι : Type*} (S : Finset ι) (B : Matrix ι ι ℤ)
    (r : ℤ) (q : ℝ) (x : ι → ℝ) (k : ι) : ℝ :=
  (q ^ r.toNat * clusterPositiveMonomial S B x k +
    q ^ (-r).toNat * clusterNegativeMonomial S B x k) / x k

/-- Actual mutable-variable update; the frozen coefficient is not changed. -/
def clusterMutateValues {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (B : Matrix ι ι ℤ) (r : ℤ) (q : ℝ) (x : ι → ℝ) (k : ι) : ι → ℝ :=
  Function.update x k (clusterExchangeValue S B r q x k)

private lemma local_positive_factor {ι : Type*} [DecidableEq ι]
    (φ : ι → Option (Fin 5)) (lab : Fin 5 → ι) (hinj : Function.Injective lab)
    (hφ : ∀ i j, φ i = some j ↔ i = lab j) (k : ι) (hk : φ k = some 4)
    (x : ι → ℝ) (i : ι) :
    x i ^ ((FlipPatch.pull φ FlipPatch.before) i k).toNat =
      (if i = lab 0 then x i else 1) * (if i = lab 2 then x i else 1) := by
  have hlabel (j : Fin 5) : φ (lab j) = some j := (hφ (lab j) j).mpr rfl
  cases hi : φ i with
  | none =>
      have h0 : i ≠ lab 0 := by intro h; have := (hφ i 0).mpr h; simp [hi] at this
      have h2 : i ≠ lab 2 := by intro h; have := (hφ i 2).mpr h; simp [hi] at this
      simp [FlipPatch.pull, hi, hk, h0, h2]
  | some j =>
      have he : i = lab j := (hφ i j).mp hi
      subst i
      fin_cases j <;> simp [FlipPatch.pull, hlabel, hk, FlipPatch.before, hinj.eq_iff]

private lemma local_negative_factor {ι : Type*} [DecidableEq ι]
    (φ : ι → Option (Fin 5)) (lab : Fin 5 → ι) (hinj : Function.Injective lab)
    (hφ : ∀ i j, φ i = some j ↔ i = lab j) (k : ι) (hk : φ k = some 4)
    (x : ι → ℝ) (i : ι) :
    x i ^ (-(FlipPatch.pull φ FlipPatch.before) i k).toNat =
      (if i = lab 1 then x i else 1) * (if i = lab 3 then x i else 1) := by
  have hlabel (j : Fin 5) : φ (lab j) = some j := (hφ (lab j) j).mpr rfl
  cases hi : φ i with
  | none =>
      have h1 : i ≠ lab 1 := by intro h; have := (hφ i 1).mpr h; simp [hi] at this
      have h3 : i ≠ lab 3 := by intro h; have := (hφ i 3).mpr h; simp [hi] at this
      simp [FlipPatch.pull, hi, hk, h1, h3]
  | some j =>
      have he : i = lab j := (hφ i j).mp hi
      subst i
      fin_cases j <;> simp [FlipPatch.pull, hlabel, hk, FlipPatch.before, hinj.eq_iff]

/-- The full positive exchange product is precisely the pair of opposite sides. -/
theorem clusterPositiveMonomial_local {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (φ : ι → Option (Fin 5)) (lab : Fin 5 → ι)
    (hinj : Function.Injective lab) (hφ : ∀ i j, φ i = some j ↔ i = lab j)
    (k : ι) (hk : φ k = some 4) (M : Matrix ι ι ℤ) (hM : ∀ i, M i k = 0)
    (x : ι → ℝ) (h0 : lab 0 ∈ S) (h2 : lab 2 ∈ S) :
    clusterPositiveMonomial S (M + FlipPatch.pull φ FlipPatch.before) x k =
      x (lab 0) * x (lab 2) := by
  unfold clusterPositiveMonomial
  simp only [Matrix.add_apply, hM, zero_add]
  simp_rw [local_positive_factor φ lab hinj hφ k hk x]
  rw [Finset.prod_mul_distrib]
  simp [Finset.prod_ite_eq', h0, h2]

/-- The negative product is the other pair of opposite sides. -/
theorem clusterNegativeMonomial_local {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (φ : ι → Option (Fin 5)) (lab : Fin 5 → ι)
    (hinj : Function.Injective lab) (hφ : ∀ i j, φ i = some j ↔ i = lab j)
    (k : ι) (hk : φ k = some 4) (M : Matrix ι ι ℤ) (hM : ∀ i, M i k = 0)
    (x : ι → ℝ) (h1 : lab 1 ∈ S) (h3 : lab 3 ∈ S) :
    clusterNegativeMonomial S (M + FlipPatch.pull φ FlipPatch.before) x k =
      x (lab 1) * x (lab 3) := by
  unfold clusterNegativeMonomial
  simp only [Matrix.add_apply, hM, zero_add]
  simp_rw [local_negative_factor φ lab hinj hφ k hk x]
  rw [Finset.prod_mul_distrib]
  simp [Finset.prod_ite_eq', h1, h3]


private lemma pull_after_col {ι : Type*} (φ : ι → Option (Fin 5))
    (k : ι) (hk : φ k = some 4) (i : ι) :
    FlipPatch.pull φ FlipPatch.after i k = -FlipPatch.pull φ FlipPatch.before i k := by
  cases hi : φ i with
  | none => simp [FlipPatch.pull, hi, hk]
  | some j => fin_cases j <;> norm_num [FlipPatch.pull, hi, hk,
      FlipPatch.before, FlipPatch.after]

theorem clusterPositiveMonomial_local_after {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (φ : ι → Option (Fin 5)) (lab : Fin 5 → ι)
    (hinj : Function.Injective lab) (hφ : ∀ i j, φ i = some j ↔ i = lab j)
    (k : ι) (hk : φ k = some 4) (M : Matrix ι ι ℤ) (hM : ∀ i, M i k = 0)
    (x : ι → ℝ) (h1 : lab 1 ∈ S) (h3 : lab 3 ∈ S) :
    clusterPositiveMonomial S (M + FlipPatch.pull φ FlipPatch.after) x k =
      x (lab 1) * x (lab 3) := by
  have he : clusterPositiveMonomial S (M + FlipPatch.pull φ FlipPatch.after) x k =
      clusterNegativeMonomial S (M + FlipPatch.pull φ FlipPatch.before) x k := by
    unfold clusterPositiveMonomial clusterNegativeMonomial
    simp only [Matrix.add_apply, hM, zero_add, pull_after_col φ k hk]
  rw [he]
  exact clusterNegativeMonomial_local S φ lab hinj hφ k hk M hM x h1 h3

theorem clusterNegativeMonomial_local_after {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (φ : ι → Option (Fin 5)) (lab : Fin 5 → ι)
    (hinj : Function.Injective lab) (hφ : ∀ i j, φ i = some j ↔ i = lab j)
    (k : ι) (hk : φ k = some 4) (M : Matrix ι ι ℤ) (hM : ∀ i, M i k = 0)
    (x : ι → ℝ) (h0 : lab 0 ∈ S) (h2 : lab 2 ∈ S) :
    clusterNegativeMonomial S (M + FlipPatch.pull φ FlipPatch.after) x k =
      x (lab 0) * x (lab 2) := by
  have he : clusterNegativeMonomial S (M + FlipPatch.pull φ FlipPatch.after) x k =
      clusterPositiveMonomial S (M + FlipPatch.pull φ FlipPatch.before) x k := by
    unfold clusterPositiveMonomial clusterNegativeMonomial
    simp only [Matrix.add_apply, hM, zero_add, pull_after_col φ k hk, neg_neg]
  rw [he]
  exact clusterPositiveMonomial_local S φ lab hinj hφ k hk M hM x h0 h2

/-- Reduction of the literal FZ exchange value, including its diagonal division. -/
theorem clusterExchangeValue_eq_of_local {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (φ : ι → Option (Fin 5)) (lab : Fin 5 → ι)
    (hinj : Function.Injective lab) (hφ : ∀ i j, φ i = some j ↔ i = lab j)
    (k : ι) (hk : φ k = some 4) (M : Matrix ι ι ℤ) (hM : ∀ i, M i k = 0)
    (x : ι → ℝ) (hs : ∀ j : Fin 5, j ≠ 4 → lab j ∈ S)
    (r : ℤ) (q y : ℝ) (hx : x k ≠ 0)
    (hy : x k * y = q ^ r.toNat * (x (lab 0) * x (lab 2)) +
      q ^ (-r).toNat * (x (lab 1) * x (lab 3))) :
    clusterExchangeValue S (M + FlipPatch.pull φ FlipPatch.before) r q x k = y := by
  unfold clusterExchangeValue
  rw [clusterPositiveMonomial_local S φ lab hinj hφ k hk M hM x
      (hs 0 (by decide)) (hs 2 (by decide)),
    clusterNegativeMonomial_local S φ lab hinj hφ k hk M hM x
      (hs 1 (by decide)) (hs 3 (by decide))]
  apply (div_eq_iff hx).mpr
  simpa [mul_comm] using hy.symm

theorem clusterExchangeValue_eq_of_local_after {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (φ : ι → Option (Fin 5)) (lab : Fin 5 → ι)
    (hinj : Function.Injective lab) (hφ : ∀ i j, φ i = some j ↔ i = lab j)
    (k : ι) (hk : φ k = some 4) (M : Matrix ι ι ℤ) (hM : ∀ i, M i k = 0)
    (x : ι → ℝ) (hs : ∀ j : Fin 5, j ≠ 4 → lab j ∈ S)
    (r : ℤ) (q y : ℝ) (hx : x k ≠ 0)
    (hy : x k * y = q ^ r.toNat * (x (lab 0) * x (lab 2)) +
      q ^ (-r).toNat * (x (lab 1) * x (lab 3))) :
    clusterExchangeValue S (M + FlipPatch.pull φ FlipPatch.after) (-r) q x k = y := by
  unfold clusterExchangeValue
  rw [clusterPositiveMonomial_local_after S φ lab hinj hφ k hk M hM x
      (hs 1 (by decide)) (hs 3 (by decide)),
    clusterNegativeMonomial_local_after S φ lab hinj hφ k hk M hM x
      (hs 0 (by decide)) (hs 2 (by decide))]
  simp only [neg_neg]
  apply (div_eq_iff hx).mpr
  simpa [mul_comm, add_comm] using hy.symm


namespace SurfacePatchData

/-- The five current arc labels, with the pivot retaining local index four. -/
noncomputable def seedLabels {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') (j : Fin 5) : SurfaceEdge :=
  if P.reverse then P.quad.edgeSwap (P.quad.labels j) else P.quad.labels j

noncomputable def seedIndex {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') (e : SurfaceEdge) : Option (Fin 5) :=
  if P.reverse then P.quad.index (P.quad.edgeSwap e) else P.quad.index e

def seedLocalMatrix {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') : Matrix (Fin 5) (Fin 5) ℤ :=
  if P.reverse then FlipPatch.after else FlipPatch.before

lemma seedLabels_injective {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') : Function.Injective P.seedLabels := by
  intro i j hij
  cases hr : P.reverse
  · exact P.quad.labels_injective (by simpa [seedLabels, hr] using hij)
  · apply P.quad.labels_injective
    apply P.quad.edgeSwap.injective
    simpa [seedLabels, hr] using hij

lemma seedIndex_spec {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') (e : SurfaceEdge) (j : Fin 5) :
    P.seedIndex e = some j ↔ e = P.seedLabels j := by
  cases hr : P.reverse
  · simp [seedIndex, seedLabels, hr, P.quad.index_eq_some_iff, eq_comm]
  · simp only [seedIndex, seedLabels, hr, ↓reduceIte,
      P.quad.index_eq_some_iff]
    constructor
    · intro h
      have hh := congrArg P.quad.edgeSwap h
      simpa only [P.quad.edgeSwap_invol] using hh.symm
    · intro h
      rw [h]
      simp

lemma seedLabel_pivot {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') : P.seedLabels 4 = P.pivot := by
  cases hr : P.reverse <;> simp [seedLabels, pivot, hr, SurfaceQuad.labels]

lemma seedIndex_pivot {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') : P.seedIndex P.pivot = some 4 :=
  (P.seedIndex_spec _ _).mpr P.seedLabel_pivot.symm

lemma seedIndex_pivot_iff {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') (e : SurfaceEdge) :
    P.seedIndex e = some 4 ↔ e = P.pivot := by
  rw [P.seedIndex_spec, P.seedLabel_pivot]

lemma outside_seed_col {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') : ∀ e, P.outside e P.pivot = 0 := by
  cases hr : P.reverse
  · simpa [pivot, hr] using P.old_col_zero
  · simpa [pivot, hr] using P.new_col_zero

lemma seedAdjacency {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') :
    T.adjacency = P.outside + FlipPatch.pull P.seedIndex P.seedLocalMatrix := by
  rw [P.before_eq]
  cases hr : P.reverse
  · have hi : P.seedIndex = P.quad.index := by funext e; simp [seedIndex, hr]
    simp [seedLocalMatrix, hr, hi, P.quad.beforeAdj_eq_pull]
  · have he : P.quad.afterAdj =
        FlipPatch.pull (fun e => P.quad.index (P.quad.edgeSwap e)) FlipPatch.after := by
      ext i j
      have hh := congrFun (congrFun P.quad.afterAdj_relabel_eq_pull
        (P.quad.edgeSwap i)) (P.quad.edgeSwap j)
      simpa only [P.quad.edgeSwap_invol, FlipPatch.pull] using hh
    have hi : P.seedIndex = (fun e => P.quad.index (P.quad.edgeSwap e)) := by
      funext e
      simp [seedIndex, hr]
    simp [seedLocalMatrix, hr, hi, he]

lemma seedLabels_side {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') (j : Fin 5) (hj : j ≠ 4) :
    P.seedLabels j = P.quad.labels j := by
  cases hr : P.reverse <;> simp [seedLabels, hr, P.quad.edgeSwap_label, hj]

/-- Every side in the local exchange is an actual edge of the current triangulation. -/
lemma seedSides_mem {u v : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') (j : Fin 5) (hj : j ≠ 4) :
    P.seedLabels j ∈ T.edges := by
  by_contra hn
  have hz := T.adjacency_row_zero_of_not_mem (P.seedLabels j) hn P.pivot
  have he : T.adjacency (P.seedLabels j) P.pivot = P.seedLocalMatrix j 4 := by
    rw [P.seedAdjacency]
    simp only [Matrix.add_apply, P.outside_seed_col, zero_add, FlipPatch.pull,
      P.seedIndex_pivot, (P.seedIndex_spec _ _).mpr rfl]
  have hne : P.seedLocalMatrix j 4 ≠ 0 := by
    cases hr : P.reverse <;> fin_cases j <;> (try contradiction) <;>
      norm_num [seedLocalMatrix, hr, FlipPatch.before, FlipPatch.after]
  exact hne (he.symm.trans hz)

end SurfacePatchData


namespace SurfacePatchData

/-- The actual integer frozen-row entry used by this mutation. -/
theorem floor_pivot_shear {u v lo hi : ℕ} {T T' : Triangulation u v}
    (P : SurfacePatchData T T') :
    ⌊T.shear (cutColor lo hi) P.pivot⌋ =
      (if P.reverse then
        -quadShear (cutColor lo hi P.quad.a) (cutColor lo hi P.quad.b)
          (cutColor lo hi P.quad.c) (cutColor lo hi P.quad.d)
      else quadShear (cutColor lo hi P.quad.a) (cutColor lo hi P.quad.b)
          (cutColor lo hi P.quad.c) (cutColor lo hi P.quad.d)) := by
  rw [P.pivot_shear]
  cases P.reverse <;> simp only [↓reduceIte, Int.floor_intCast]

/-- A literal FZ exchange, using the full current adjacency column and its
actual frozen-row entry, produces the new normalized global coordinate. -/
theorem clusterExchangeValue_normalized {n lo hi : ℕ}
    {T T' : Triangulation 0 n} (P : SurfacePatchData T T')
    (V : ℕ → ℝ × ℝ) (q z : ℝ) (hq : q * z ^ 2 = 1) (x : SurfaceEdge → ℝ)
    (hx : ∀ e ∈ T.edges, x e = normalizedPlucker V lo hi z e.1 e.2)
    (hn : normalizedPlucker V lo hi z P.pivot.1 P.pivot.2 ≠ 0) :
    clusterExchangeValue T.edges T.adjacency
        ⌊T.shear (cutColor lo hi) P.pivot⌋ q x P.pivot =
      normalizedPlucker V lo hi z P.replacement.1 P.replacement.2 := by
  let N : SurfaceEdge → ℝ := fun e => normalizedPlucker V lo hi z e.1 e.2
  let r : ℤ := quadShear (cutColor lo hi P.quad.a) (cutColor lo hi P.quad.b)
    (cutColor lo hi P.quad.c) (cutColor lo hi P.quad.d)
  have hxk : x P.pivot = N P.pivot := hx P.pivot P.pivot_mem
  have hxne : x P.pivot ≠ 0 := hxk ▸ hn
  have hxl (j : Fin 5) : x (P.seedLabels j) = N (P.seedLabels j) := by
    by_cases hj : j = 4
    · subst j
      simpa only [P.seedLabel_pivot] using hxk
    · exact hx _ (P.seedSides_mem j hj)
  have hG := normalizedPlucker_exchange V lo hi P.quad.a P.quad.b P.quad.c P.quad.d
    P.quad.hab P.quad.hbc P.quad.hcd q z hq
  have hy : x P.pivot * N P.replacement =
      q ^ r.toNat * (x (P.seedLabels 0) * x (P.seedLabels 2)) +
        q ^ (-r).toNat * (x (P.seedLabels 1) * x (P.seedLabels 3)) := by
    rw [hxk, hxl 0, hxl 2, hxl 1, hxl 3,
      P.seedLabels_side 0 (by decide), P.seedLabels_side 2 (by decide),
      P.seedLabels_side 1 (by decide), P.seedLabels_side 3 (by decide)]
    cases hr : P.reverse <;>
      simpa [N, r, pivot, replacement, hr,
        SurfaceQuad.labels, SurfaceQuad.oldEdge, SurfaceQuad.newEdge, mul_comm] using hG
  rw [P.seedAdjacency, P.floor_pivot_shear]
  cases hr : P.reverse
  · simpa only [seedLocalMatrix, hr, Bool.false_eq_true, ↓reduceIte, r, N] using
      clusterExchangeValue_eq_of_local T.edges P.seedIndex P.seedLabels
        P.seedLabels_injective P.seedIndex_spec P.pivot P.seedIndex_pivot
        P.outside P.outside_seed_col x P.seedSides_mem r q (N P.replacement) hxne hy
  · simpa only [seedLocalMatrix, hr, ↓reduceIte, r, N] using
      clusterExchangeValue_eq_of_local_after T.edges P.seedIndex P.seedLabels
        P.seedLabels_injective P.seedIndex_spec P.pivot P.seedIndex_pivot
        P.outside P.outside_seed_col x P.seedSides_mem r q (N P.replacement) hxne hy

/-- Coordinate coherence is preserved by the actual FZ value update and the
necessary transport of the diagonal label. All divisors are justified. -/
theorem cluster_values_coherent {n lo hi : ℕ}
    {T T' : Triangulation 0 n} (P : SurfacePatchData T T')
    (V : ℕ → ℝ × ℝ) (q z : ℝ) (hq : q * z ^ 2 = 1) (x : SurfaceEdge → ℝ)
    (hx : ∀ e ∈ T.edges, x e = normalizedPlucker V lo hi z e.1 e.2)
    (hpos : ∀ i j, i < j → j ≤ n → 0 < normalizedPlucker V lo hi z i j) :
    ∀ e ∈ T'.edges,
      clusterMutateValues T.edges T.adjacency
          ⌊T.shear (cutColor lo hi) P.pivot⌋ q x P.pivot (P.quad.edgeSwap e) =
        normalizedPlucker V lo hi z e.1 e.2 := by
  have hp := T.mem_edges_bounds P.pivot_mem
  have hn : normalizedPlucker V lo hi z P.pivot.1 P.pivot.2 ≠ 0 :=
    ne_of_gt (hpos P.pivot.1 P.pivot.2 hp.2.1 hp.2.2)
  have hnew := P.clusterExchangeValue_normalized V q z hq x hx hn
  intro e he
  by_cases her : e = P.replacement
  · subst e
    simpa only [P.swap_replacement, clusterMutateValues, Function.update_self] using hnew
  · have hep : e ≠ P.pivot := by
      intro hep
      subst e
      have hh := (P.mem_edges_swap_iff P.pivot).mp he
      rw [P.swap_pivot] at hh
      exact P.replacement_not_mem hh
    have hswap : P.quad.edgeSwap e = e := by
      rw [P.edgeSwap_eq]
      exact Equiv.swap_apply_of_ne_of_ne hep her
    have hne : P.quad.edgeSwap e ≠ P.pivot := by simpa only [hswap] using hep
    unfold clusterMutateValues
    rw [hswap, Function.update_of_ne hep]
    exact hx e (by simpa only [hswap] using (P.mem_edges_swap_iff e).mp he)

end SurfacePatchData


/-- Dropping variables specialized to one preserves the literal exchange products. -/
theorem clusterExchangeValue_restrict {ι : Type*} [DecidableEq ι]
    (S M : Finset ι) (hMS : M ⊆ S) (B : Matrix ι ι ℤ) (r : ℤ)
    (q : ℝ) (x : ι → ℝ) (k : ι)
    (h1 : ∀ i ∈ S, i ∉ M → x i = 1) :
    clusterExchangeValue S B r q x k = clusterExchangeValue M B r q x k := by
  have hp : clusterPositiveMonomial M B x k = clusterPositiveMonomial S B x k := by
    apply Finset.prod_subset hMS
    intro i hi hn
    rw [h1 i hi hn]
    simp
  have hn : clusterNegativeMonomial M B x k = clusterNegativeMonomial S B x k := by
    apply Finset.prod_subset hMS
    intro i hi hn
    rw [h1 i hi hn]
    simp
  unfold clusterExchangeValue
  rw [hp, hn]

end
end KLL
