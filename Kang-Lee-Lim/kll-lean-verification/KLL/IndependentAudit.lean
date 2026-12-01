import KLL.Conjecture

/-!
# Independent scope and axiom audit

This module deliberately uses only the public theorem interfaces. Its
examples are universally quantified scope checks, not bounded computations.
The final axiom reports must contain only Lean's standard classical axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no conjecture, recurrence
bridge, normalization, real-rootedness, or log-concavity axiom.
-/

namespace KLL.IndependentAudit
open Polynomial

/-- Ordinary polygon triangulations are covered without assuming a binary
decomposition or a crossing-strip certificate. -/
example {n : ℕ} (E : MaximalNoncrossing 0 n) (hn : 0 < n) :
    ∃ T : Triangulation 0 n, T.edges = E.edges := E.exists_recursive hn

/-- Genuine target-producing FZ paths exist, so polynomial representation
by every such path is not a vacuous predicate. -/
example {n : ℕ} (T : Triangulation 0 n) (lo hi b : ℕ)
    (hb0 : 0 < b) (hbn : b ≤ n) (hlo : 0 < lo) (q : ℝ) (hq : 0 < q) :
    ∃ S' : ClusterState n, ClusterPath lo hi q ⟨T,fun _ => 1⟩ S' ∧
      (0,b) ∈ S'.1.edges ∧
      S'.2 (0,b) = (T.cPolynomial lo hi b hb0 hbn).eval q :=
  exists_clusterPath_target T lo hi b hb0 hbn hlo q hq

/-- The final result needs only geometric input data; no UV, root, or
coefficient inequality premise appears in its application. -/
example {n : ℕ} (T : Triangulation 0 n) (lo hi b : ℕ)
    (hb0 : 0 < b) (hbn : b ≤ n) (hlo : 0 < lo) :
    ∃! p : ℝ[X], RepresentsClusterArc T lo hi b p ∧ CoeffLC p ∧
      NaturalCoeffs p ∧
      (∀ z : ℂ, aeval z p = 0 → z.im = 0 ∧ z.re < 0) :=
  kang_lee_lim_conjecture T lo hi b hb0 hbn hlo

/-- The same full source conclusion takes an arbitrary maximal noncrossing
edge set, using its proved realization rather than an extra premise. -/
example {n : ℕ} (E : MaximalNoncrossing 0 n) (lo hi b : ℕ)
    (hb0 : 0 < b) (hbn : b ≤ n) (hlo : 0 < lo) :
    ∃! p : ℝ[X],
      RepresentsClusterArc (E.toRecursive (by omega)) lo hi b p ∧ CoeffLC p ∧
      NaturalCoeffs p ∧
      (∀ z : ℂ, aeval z p = 0 → z.im = 0 ∧ z.re < 0) :=
  kang_lee_lim_conjecture_maximalNoncrossing E lo hi b hb0 hbn hlo

end KLL.IndependentAudit

#print axioms KLL.MaximalNoncrossing.exists_recursive
#print axioms KLL.Triangulation.mem_arcTrace_edges
#print axioms KLL.Triangulation.Flip.exists_surfacePatch
#print axioms KLL.Triangulation.exists_positive_normalized_realization
#print axioms KLL.SurfacePatchData.adjacency_mutation
#print axioms KLL.SurfacePatchData.shear_mutation
#print axioms KLL.Triangulation.shear_internal_integral
#print axioms KLL.SurfacePatchData.integer_shear_mutation_at
#print axioms KLL.clusterStep_actual_source_update
#print axioms KLL.clusterPath_target_unique
#print axioms KLL.exists_clusterPath_target
#print axioms KLL.clusterPath_exchange_mutable_only
#print axioms KLL.represents_clusterArc_unique
#print axioms KLL.kang_lee_lim_conjecture
#print axioms KLL.kang_lee_lim_conjecture_maximalNoncrossing
