import KLL.ClusterSeeds
import KLL.SurfaceIntegral
import KLL.Verified

namespace KLL
noncomputable section
open Polynomial

/-- A labelled geometric seed with its specialized mutable and boundary values.
Actual matrices are `T.adjacency` and `T.shear`, not arbitrary assumptions. -/
abbrev ClusterState (n : ℕ) := Σ T : Triangulation 0 n, SurfaceEdge → ℝ

/-- Literal FZ variable mutation followed by the harmless relabelling that
replaces the old diagonal's name by the new one. On the mutable pivot the
global rational shear is proved integral by `pivot_shear`. -/
def patchUpdatedValues {n : ℕ} {T T' : Triangulation 0 n}
    (P : SurfacePatchData T T') (lo hi : ℕ) (q : ℝ) (x : SurfaceEdge → ℝ) :
    SurfaceEdge → ℝ :=
  clusterMutateValues T.edges T.adjacency
    (Int.floor (T.shear (cutColor lo hi) P.pivot)) q x P.pivot ∘ P.quad.edgeSwap

/-- One actual polygon flip, using the original finite FZ exchange products. -/
def ClusterStep {n : ℕ} (lo hi : ℕ) (q : ℝ)
    (S S' : ClusterState n) : Prop :=
  ∃ hflip : Triangulation.Flip S.1 S'.1,
    ∃ P : SurfacePatchData S.1 S'.1, S'.2 = patchUpdatedValues P lo hi q S.2

/-- All finite mutation sequences, including the empty sequence. -/
def ClusterPath {n : ℕ} (lo hi : ℕ) (q : ℝ) :
    ClusterState n → ClusterState n → Prop := Relation.ReflTransGen (ClusterStep lo hi q)

theorem clusterStep_exists {n lo hi : ℕ} (T : Triangulation 0 n)
    (q : ℝ) (x : SurfaceEdge → ℝ) {T' : Triangulation 0 n}
    (hflip : Triangulation.Flip T T') :
    ∃ y : SurfaceEdge → ℝ, ClusterStep lo hi q ⟨T,x⟩ ⟨T',y⟩ := by
  rcases hflip.exists_surfacePatch with ⟨P⟩
  exact ⟨patchUpdatedValues P lo hi q x, hflip, P, rfl⟩

/-- Every allowed mutable column has a next step; the geometric encoding
does not discard any source mutation direction. -/
theorem clusterStep_exists_at_every_mutable {n lo hi : ℕ} (T : Triangulation 0 n)
    (q : ℝ) (x : SurfaceEdge → ℝ) (i j : ℕ)
    (he : (i,j) ∈ T.edges) (hgap : i+1 < j) (hroot : (i,j) ≠ (0,n)) :
    ∃ T' : Triangulation 0 n, ∃ P : SurfacePatchData T T',
      Triangulation.Flip T T' ∧ P.pivot = (i,j) ∧
      ClusterStep lo hi q ⟨T,x⟩ ⟨T',patchUpdatedValues P lo hi q x⟩ := by
  obtain ⟨T',hf,hr⟩ := T.exists_flip_of_internal_edge i j he hgap hroot
  rcases hf.exists_surfacePatch with ⟨P⟩
  have hep := P.eq_pivot_of_removed (i,j) he hr
  exact ⟨T',P,hf,hep.symm,hf,P,rfl⟩

/-- Any geometric flip sequence lifts to the literal specialized FZ updates. -/
theorem clusterPath_lift_flipStar {n lo hi : ℕ} {T T' : Triangulation 0 n}
    (q : ℝ) (x : SurfaceEdge → ℝ) (hf : Triangulation.FlipStar T T') :
    ∃ y : SurfaceEdge → ℝ, ClusterPath lo hi q ⟨T,x⟩ ⟨T',y⟩ := by
  induction hf with
  | refl => exact ⟨x,Relation.ReflTransGen.refl⟩
  | @tail T' T'' h hstep ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := clusterStep_exists (lo := lo) (hi := hi) T' q y hstep
    exact ⟨z,hy.tail hz⟩

/-- Coordinate invariance for one literal FZ step. -/
theorem clusterStep_coherent {n lo hi : ℕ} (V : ℕ → ℝ × ℝ)
    (q z : ℝ) (hq : q*z^2=1)
    (hpos : ∀ i j, i < j → j ≤ n → 0 < normalizedPlucker V lo hi z i j)
    {S S' : ClusterState n} (hstep : ClusterStep lo hi q S S')
    (hx : ∀ e ∈ S.1.edges, S.2 e = normalizedPlucker V lo hi z e.1 e.2) :
    ∀ e ∈ S'.1.edges, S'.2 e = normalizedPlucker V lo hi z e.1 e.2 := by
  obtain ⟨hflip,P,hy⟩ := hstep
  rw [hy]
  exact P.cluster_values_coherent V q z hq S.2 hx hpos

/-- Every finite FZ path has the same global normalized coordinates. -/
theorem clusterPath_coherent {n lo hi : ℕ} (V : ℕ → ℝ × ℝ)
    (q z : ℝ) (hq : q*z^2=1)
    (hpos : ∀ i j, i < j → j ≤ n → 0 < normalizedPlucker V lo hi z i j)
    {S S' : ClusterState n} (hpath : ClusterPath lo hi q S S')
    (hx : ∀ e ∈ S.1.edges, S.2 e = normalizedPlucker V lo hi z e.1 e.2) :
    ∀ e ∈ S'.1.edges, S'.2 e = normalizedPlucker V lo hi z e.1 e.2 := by
  induction hpath with
  | refl => exact hx
  | tail h hs ih => exact clusterStep_coherent V q z hq hpos hs ih

/-- Every mutation path ending at the target arc has the SAME value, equal
to the polynomial whose coefficient theorem was proved geometrically. -/
theorem clusterPath_target_unique {n : ℕ} (T : Triangulation 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) (hlo : 0 < lo)
    (q : ℝ) (hq : 0 < q) {S' : ClusterState n}
    (hpath : ClusterPath lo hi q ⟨T,fun _ => 1⟩ S')
    (htarget : (0,b) ∈ S'.1.edges) :
    S'.2 (0,b) = (T.cPolynomial lo hi b hb0 hbn).eval q := by
  obtain ⟨z,hz,hqz,V,hinit,hpos,hval⟩ := T.exists_positive_normalized_realization hlo q hq
  have hx : ∀ e ∈ T.edges, (1 : ℝ) = normalizedPlucker V lo hi z e.1 e.2 := by
    intro e he
    exact (hinit e.1 e.2 he).symm
  have hall := clusterPath_coherent V q z hqz hpos hpath hx
  exact (hall (0,b) htarget).trans (hval b hb0 hbn)

/-- An actual FZ path reaches every target arc; the representative is not
defined by a vacuous universal quantifier over nonexistent paths. -/
theorem exists_clusterPath_target {n : ℕ} (T : Triangulation 0 n)
    (lo hi b : ℕ) (hb0 : 0 < b) (hbn : b ≤ n) (hlo : 0 < lo)
    (q : ℝ) (hq : 0 < q) :
    ∃ S' : ClusterState n, ClusterPath lo hi q ⟨T,fun _ => 1⟩ S' ∧
      (0,b) ∈ S'.1.edges ∧
      S'.2 (0,b) = (T.cPolynomial lo hi b hb0 hbn).eval q := by
  obtain ⟨T',hf,hm⟩ := T.exists_flipStar_containing_rootChord b hb0 hbn
  obtain ⟨y,hy⟩ := clusterPath_lift_flipStar (lo := lo) (hi := hi) q (fun _ => 1) hf
  exact ⟨⟨T',y⟩,hy,hm,clusterPath_target_unique T lo hi b hb0 hbn hlo q hq hy hm⟩

end
end KLL
