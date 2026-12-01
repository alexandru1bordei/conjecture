import KLL.SurfaceFrozenMutation
import KLL.Flippable

namespace KLL

lemma quadShear_bounds (a b c d : Bool) :
    (-1 : ℤ) ≤ quadShear a b c d ∧ quadShear a b c d ≤ 1 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [quadShear, quadFirst, quadSecond]

namespace Triangulation

/-- The one-lamination frozen row is genuinely integral on EVERY mutable
column. No integrality is asserted for supplementary boundary columns.
The bounds also recover the three possible disk shear coordinates. -/
theorem shear_internal_integral {u v : ℕ} (T : Triangulation u v)
    (σ : ℕ → Bool) (i j : ℕ) (he : (i,j) ∈ T.edges)
    (hgap : i + 1 < j) (hroot : (i,j) ≠ (u,v)) :
    ∃ z : ℤ, T.shear σ (i,j) = (z : ℚ) ∧ -1 ≤ z ∧ z ≤ 1 := by
  obtain ⟨T', hflip, hremoved⟩ := T.exists_flip_of_internal_edge i j he hgap hroot
  rcases hflip.exists_surfacePatch with ⟨P⟩
  have hep := P.eq_pivot_of_removed (i,j) he hremoved
  let z : ℤ := if P.reverse then
      -quadShear (σ P.quad.a) (σ P.quad.b) (σ P.quad.c) (σ P.quad.d)
    else quadShear (σ P.quad.a) (σ P.quad.b) (σ P.quad.c) (σ P.quad.d)
  refine ⟨z, ?_, ?_⟩
  · rw [hep]
    exact P.pivot_shear σ
  · have hb := quadShear_bounds (σ P.quad.a) (σ P.quad.b) (σ P.quad.c) (σ P.quad.d)
    dsimp [z]
    cases P.reverse <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

end Triangulation
end KLL
