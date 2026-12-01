import KLL.Flips

namespace KLL
namespace Triangulation

/-- Every internal diagonal of an arbitrary triangulation is the diagonal
removed by an actual quadrilateral flip. -/
theorem exists_flip_of_internal_edge {u v : ℕ} (T : Triangulation u v)
    (i j : ℕ) (hij : (i, j) ∈ T.edges) (hgap : i + 1 < j)
    (hroot : (i, j) ≠ (u, v)) :
    ∃ T' : Triangulation u v, Flip T T' ∧ (i, j) ∉ T'.edges := by
  induction T generalizing i j with
  | edge u =>
      have := (Triangulation.edge u).mem_edges_bounds hij
      omega
  | @split u v w huw hwv L R ihL ihR =>
      simp only [edges, Finset.mem_insert, Finset.mem_union] at hij
      rcases hij with hij | hij | hij
      · exact False.elim (hroot hij)
      · by_cases hchild : (i, j) = (u, w)
        · cases hchild
          cases L with
          | edge u => omega
          | @split u w x hux hxw A B =>
              let T' : Triangulation u v :=
                .split x hux (by omega) A (.split w hxw hwv B R)
              refine ⟨T', Flip.rotate hux hxw hwv A B R, ?_⟩
              intro hmem
              simp only [T', edges, Finset.mem_insert, Finset.mem_union, or_assoc] at hmem
              rcases hmem with hmem | hmem | hmem | hmem | hmem
              · simp only [Prod.mk.injEq] at hmem
                omega
              · have := A.mem_edges_bounds hmem
                omega
              · simp only [Prod.mk.injEq] at hmem
                omega
              · have := B.mem_edges_bounds hmem
                omega
              · have := R.mem_edges_bounds hmem
                omega
        · obtain ⟨L', hflip, hnot⟩ := ihL i j hij hgap hchild
          refine ⟨.split w huw hwv L' R, Flip.left_context huw hwv hflip R, ?_⟩
          intro hmem
          simp only [edges, Finset.mem_insert, Finset.mem_union] at hmem
          rcases hmem with hmem | hmem | hmem
          · exact hroot hmem
          · exact hnot hmem
          · have hbL := L.mem_edges_bounds hij
            have hbR := R.mem_edges_bounds hmem
            omega
      · by_cases hchild : (i, j) = (w, v)
        · cases hchild
          cases R with
          | edge w => omega
          | @split w v x hwx hxv B C =>
              let T' : Triangulation u v :=
                .split x (by omega) hxv (.split w huw hwx L B) C
              refine ⟨T', Flip.symm (Flip.rotate huw hwx hxv L B C), ?_⟩
              intro hmem
              simp only [T', edges, Finset.mem_insert, Finset.mem_union, or_assoc] at hmem
              rcases hmem with hmem | hmem | hmem | hmem | hmem
              · simp only [Prod.mk.injEq] at hmem
                omega
              · simp only [Prod.mk.injEq] at hmem
                omega
              · have := L.mem_edges_bounds hmem
                omega
              · have := B.mem_edges_bounds hmem
                omega
              · have := C.mem_edges_bounds hmem
                omega
        · obtain ⟨R', hflip, hnot⟩ := ihR i j hij hgap hchild
          refine ⟨.split w huw hwv L R', Flip.right_context huw hwv L hflip, ?_⟩
          intro hmem
          simp only [edges, Finset.mem_insert, Finset.mem_union] at hmem
          rcases hmem with hmem | hmem | hmem
          · exact hroot hmem
          · have hbL := L.mem_edges_bounds hmem
            have hbR := R.mem_edges_bounds hij
            omega
          · exact hnot hmem

end Triangulation
end KLL
