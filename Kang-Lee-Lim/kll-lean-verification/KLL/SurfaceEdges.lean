import KLL.MaximalTriangulation
import KLL.SurfacePatch

namespace KLL
namespace Triangulation

/-- The ordinary edges of every recursively triangulated polygon are noncrossing. -/
theorem edges_noncrossing {u v : ℕ} (T : Triangulation u v) :
    ∀ {i j k l : ℕ}, (i,j) ∈ T.edges → (k,l) ∈ T.edges →
      ¬ ChordsCross i j k l := by
  induction T with
  | edge u =>
      intro i j k l hij hkl
      simp only [edges, Finset.mem_singleton] at hij hkl
      cases hij
      cases hkl
      unfold ChordsCross
      omega
  | @split u v w huw hwv L R ihL ihR =>
      intro i j k l hij hkl
      have hbi := (Triangulation.split w huw hwv L R).mem_edges_bounds hij
      have hbk := (Triangulation.split w huw hwv L R).mem_edges_bounds hkl
      simp only [edges, Finset.mem_insert, Finset.mem_union] at hij hkl
      rcases hij with hij | hij | hij
      · cases hij
        unfold ChordsCross
        omega
      · rcases hkl with hkl | hkl | hkl
        · cases hkl
          unfold ChordsCross
          omega
        · exact ihL hij hkl
        · have hi := L.mem_edges_bounds hij
          have hk := R.mem_edges_bounds hkl
          unfold ChordsCross
          omega
      · rcases hkl with hkl | hkl | hkl
        · cases hkl
          unfold ChordsCross
          omega
        · have hi := R.mem_edges_bounds hij
          have hk := L.mem_edges_bounds hkl
          unfold ChordsCross
          omega
        · exact ihR hij hkl

end Triangulation

namespace SurfaceQuad

theorem new_not_mem_of_old_mem {u v : ℕ} (Q : SurfaceQuad) (T : Triangulation u v)
    (ho : Q.oldEdge ∈ T.edges) : Q.newEdge ∉ T.edges := by
  intro hn
  exact T.edges_noncrossing ho hn (Or.inl ⟨Q.hab, Q.hbc, Q.hcd⟩)

theorem old_not_mem_of_new_mem {u v : ℕ} (Q : SurfaceQuad) (T : Triangulation u v)
    (hn : Q.newEdge ∈ T.edges) : Q.oldEdge ∉ T.edges := by
  intro ho
  exact Q.new_not_mem_of_old_mem T ho hn

end SurfaceQuad
end KLL
