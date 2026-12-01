import KLL.Verified
import KLL.NaturalCoeffs
import KLL.MaximalTriangulation
import KLL.SurfaceIntegral
import KLL.BoundarySpecialization
import KLL.IntegerMutation

/-!
# The disk conjecture for ordinary polygon triangulations

The initial triangulation may be presented as an arbitrary finite maximal
noncrossing chord set. Its recursive realization is a proved construction,
not a hypothesis that its coefficient polynomial has a special shape.
The chord's starting endpoint is the first vertex in the cyclic listing;
the terminal endpoint is any `b` with `0 < b ≤ n`.
-/

namespace KLL
open Polynomial

namespace MaximalNoncrossing

/-- The polygon coefficient polynomial for an ordinary maximal noncrossing
triangulation, using its proved recursive realization. The source-cluster
identification is assembled below through actual FZ mutation paths. -/
noncomputable def cPolynomial {n : ℕ} (E : MaximalNoncrossing 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) : ℝ[X] :=
  (E.toRecursive (by omega)).cPolynomial lo hi b hb0 hbn

theorem cPolynomial_logConcavity {n : ℕ} (E : MaximalNoncrossing 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) :
    CoeffLC (E.cPolynomial lo hi b hb0 hbn) :=
  ptolemy_disk_logConcavity (E.toRecursive (by omega)) lo hi b hb0 hbn

theorem cPolynomial_negativeRoots {n : ℕ} (E : MaximalNoncrossing 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) :
    ∀ z : ℂ, aeval z (E.cPolynomial lo hi b hb0 hbn) = 0 →
      z.im = 0 ∧ z.re < 0 :=
  ptolemy_disk_negativeRoots (E.toRecursive (by omega)) lo hi b hb0 hbn

theorem cPolynomial_naturalCoeffs {n : ℕ} (E : MaximalNoncrossing 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) :
    NaturalCoeffs (E.cPolynomial lo hi b hb0 hbn) :=
  (E.toRecursive (by omega)).cPolynomial_naturalCoeffs lo hi b hb0 hbn

end MaximalNoncrossing

/-- A polynomial represents the source cluster arc when its value agrees
with EVERY actual finite FZ mutation path which produces that arc.
No recurrence decomposition, normalization, or root property is assumed. -/
def RepresentsClusterArc {n : ℕ} (T : Triangulation 0 n)
    (lo hi b : ℕ) (p : ℝ[X]) : Prop :=
  ∀ q : ℝ, 0 < q → ∀ S' : ClusterState n,
    ClusterPath lo hi q ⟨T,fun _ => 1⟩ S' → (0,b) ∈ S'.1.edges →
      S'.2 (0,b) = p.eval q

/-- Recomputing geometric seed matrices in `ClusterStep` is proved to be
the literal source FZ update: it changes an actual mutable column, uses
the full exchange-value formula, mutates the principal matrix, and mutates
the INTEGER frozen row on every mutable column. These are conclusions,
not additional conditions imposed on the path. -/
theorem clusterStep_actual_source_update {n lo hi : ℕ} (q : ℝ)
    {S S' : ClusterState n} (hs : ClusterStep lo hi q S S') :
    ∃ P : SurfacePatchData S.1 S'.1,
      S'.2 = patchUpdatedValues P lo hi q S.2 ∧
      P.pivot ∈ S.1.mutableEdges ∧
      FlipPatch.matrixMutation S.1.adjacency P.pivot =
        (fun i j => S'.1.adjacency (P.quad.edgeSwap i) (P.quad.edgeSwap j)) ∧
      (∀ e ∈ S.1.mutableEdges,
        integerFrozenMutation S.1.adjacency
          (fun j => Int.floor (S.1.shear (cutColor lo hi) j)) P.pivot e =
        Int.floor (S'.1.shear (cutColor lo hi) (P.quad.edgeSwap e))) := by
  obtain ⟨hflip, P, hvalues⟩ := hs
  refine ⟨P, hvalues, Finset.mem_filter.mpr P.pivot_internal, P.adjacency_mutation, ?_⟩
  intro e he
  rcases Finset.mem_filter.mp he with ⟨he, hgap, hroot⟩
  rcases e with ⟨i,j⟩
  exact P.integer_shear_mutation_at i j he hgap hroot

theorem canonical_represents_clusterArc {n : ℕ} (T : Triangulation 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) (hlo : 0 < lo) :
    RepresentsClusterArc T lo hi b (T.cPolynomial lo hi b hb0 hbn) := by
  intro q hq S' hpath htarget
  exact clusterPath_target_unique T lo hi b hb0 hbn hlo q hq hpath htarget

/-- The coefficient polynomial is unique, because genuine target-producing
paths exist for every positive frozen value and polynomial evaluation is
injective on that infinite set. -/
theorem represents_clusterArc_unique {n : ℕ} (T : Triangulation 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) (hlo : 0 < lo)
    (p : ℝ[X]) (hp : RepresentsClusterArc T lo hi b p) :
    p = T.cPolynomial lo hi b hb0 hbn := by
  apply polynomial_eq_of_positive_evals
  intro q hq
  obtain ⟨S', hpath, htarget, hvalue⟩ :=
    exists_clusterPath_target T lo hi b hb0 hbn hlo q hq
  exact (hp q hq S' hpath htarget).symm.trans hvalue

/-- Kang--Lee--Lim's full disk conjecture, with a stronger conclusion:
the unique coefficient polynomial of the arc under the literal FZ mutation
rules has natural coefficients, is log-concave, and has only negative real
zeros. All polygon sizes, triangulations, interval cuts, and target arcs
are quantified; no key reduction is supplied as a premise. -/
theorem kang_lee_lim_conjecture {n : ℕ} (T : Triangulation 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) (hlo : 0 < lo) :
    ∃! p : ℝ[X], RepresentsClusterArc T lo hi b p ∧ CoeffLC p ∧
      NaturalCoeffs p ∧
      (∀ z : ℂ, aeval z p = 0 → z.im = 0 ∧ z.re < 0) := by
  refine ⟨T.cPolynomial lo hi b hb0 hbn, ?_, ?_⟩
  · exact ⟨canonical_represents_clusterArc T lo hi b hb0 hbn hlo,
      ptolemy_disk_logConcavity T lo hi b hb0 hbn,
      T.cPolynomial_naturalCoeffs lo hi b hb0 hbn,
      ptolemy_disk_negativeRoots T lo hi b hb0 hbn⟩
  · intro p hp
    exact represents_clusterArc_unique T lo hi b hb0 hbn hlo p hp.1

/-- Every polynomial expression obtained for the source cluster arc has
the conjectured coefficient inequality, independently of the mutation path. -/
theorem source_cluster_polynomial_logConcavity {n : ℕ} (T : Triangulation 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) (hlo : 0 < lo)
    (p : ℝ[X]) (hp : RepresentsClusterArc T lo hi b p) : CoeffLC p := by
  rw [represents_clusterArc_unique T lo hi b hb0 hbn hlo p hp]
  exact ptolemy_disk_logConcavity T lo hi b hb0 hbn

/-- The same full source theorem starting from an arbitrary ordinary maximal
noncrossing polygon triangulation, rather than a preselected binary encoding. -/
theorem kang_lee_lim_conjecture_maximalNoncrossing {n : ℕ}
    (E : MaximalNoncrossing 0 n) (lo hi b : ℕ)
    (hb0 : 0 < b) (hbn : b ≤ n) (hlo : 0 < lo) :
    ∃! p : ℝ[X],
      RepresentsClusterArc (E.toRecursive (by omega)) lo hi b p ∧ CoeffLC p ∧
      NaturalCoeffs p ∧
      (∀ z : ℂ, aeval z p = 0 → z.im = 0 ∧ z.re < 0) :=
  kang_lee_lim_conjecture (E.toRecursive (by omega)) lo hi b hb0 hbn hlo

end KLL
