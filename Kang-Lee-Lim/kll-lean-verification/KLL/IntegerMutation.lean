import KLL.SurfaceIntegral
import KLL.Plucker

namespace KLL

/-- The literal integer FZ update of a frozen row. Only mutable columns
are asserted integral in the global geometric model. -/
def integerFrozenMutation {ι : Type*} [DecidableEq ι]
    (B : Matrix ι ι ℤ) (r : ι → ℤ) (k : ι) : ι → ℤ := fun j =>
  if j = k then -r j else
    r j + max (r k) 0 * max (B k j) 0 - max (-r k) 0 * max (-B k j) 0

theorem integerFrozenMutation_cast {ι : Type*} [DecidableEq ι]
    (B : Matrix ι ι ℤ) (r : ι → ℤ) (k j : ι) :
    (integerFrozenMutation B r k j : ℚ) =
      FlipPatch.frozenMutation B (fun i => (r i : ℚ)) k j := by
  by_cases hj : j = k
  · simp [integerFrozenMutation, FlipPatch.frozenMutation, hj]
  · simp [integerFrozenMutation, FlipPatch.frozenMutation, hj]

theorem integerFrozenMutation_floor_cast_at {ι : Type*} [DecidableEq ι]
    (B : Matrix ι ι ℤ) (s : ι → ℚ) (k j : ι)
    (hk : ∃ z : ℤ, s k = (z : ℚ)) (hj : ∃ z : ℤ, s j = (z : ℚ)) :
    (integerFrozenMutation B (fun i => Int.floor (s i)) k j : ℚ) =
      FlipPatch.frozenMutation B s k j := by
  rw [integerFrozenMutation_cast]
  obtain ⟨a,ha⟩ := hk
  obtain ⟨b,hb⟩ := hj
  by_cases h : j = k
  · simp [FlipPatch.frozenMutation,h,ha]
  · simp [FlipPatch.frozenMutation,h,ha,hb]

namespace SurfacePatchData

/-- On every source mutable column the actual integer frozen matrix row
updates by the original FZ formula, without rounding a nonintegral boundary
column or introducing a rational-coefficient cluster algebra. -/
theorem integer_shear_mutation_at {n lo hi : ℕ} {T T' : Triangulation 0 n}
    (P : SurfacePatchData T T') (i j : ℕ) (he : (i,j) ∈ T.edges)
    (hgap : i+1 < j) (hroot : (i,j) ≠ (0,n)) :
    integerFrozenMutation T.adjacency
        (fun e => Int.floor (T.shear (cutColor lo hi) e)) P.pivot (i,j) =
      Int.floor (T'.shear (cutColor lo hi) (P.quad.edgeSwap (i,j))) := by
  have hk : ∃ z : ℤ, T.shear (cutColor lo hi) P.pivot = (z : ℚ) :=
    ⟨_,P.pivot_shear _⟩
  obtain ⟨z,hz,hzlo,hzhi⟩ := T.shear_internal_integral (cutColor lo hi) i j he hgap hroot
  have hcast := integerFrozenMutation_floor_cast_at T.adjacency
    (T.shear (cutColor lo hi)) P.pivot (i,j) hk ⟨z,hz⟩
  have hQ := cut_quadrilateralColors (lo := lo) (hi := hi)
    P.quad.hab P.quad.hbc P.quad.hcd
  rw [P.shear_mutation _ hQ] at hcast
  have hfloor := congrArg Int.floor hcast
  simpa only [Int.floor_intCast,Function.comp_apply] using hfloor

end SurfacePatchData
end KLL
