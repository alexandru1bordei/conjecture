import KLL.ClusterPaths

namespace KLL

/-- The boundary edges of the polygon rooted at `(u,v)`. -/
def IsBoundaryEdge (u v : ℕ) (e : SurfaceEdge) : Prop :=
  e = (u,v) ∨ e.2 = e.1 + 1

namespace Triangulation

/-- The actual mutable columns: all current edges except polygon boundary sides. -/
def mutableEdges {u v : ℕ} (T : Triangulation u v) : Finset SurfaceEdge :=
  T.edges.filter (fun e => e.1 + 1 < e.2 ∧ e ≠ (u,v))

theorem mutableEdges_subset {u v : ℕ} (T : Triangulation u v) :
    T.mutableEdges ⊆ T.edges := Finset.filter_subset _ _

theorem boundary_of_not_mutable {u v : ℕ} (T : Triangulation u v)
    (e : SurfaceEdge) (he : e ∈ T.edges) (hn : e ∉ T.mutableEdges) :
    IsBoundaryEdge u v e := by
  have hb := T.mem_edges_bounds he
  by_cases hr : e = (u,v)
  · exact Or.inl hr
  · right
    have hg : ¬ e.1 + 1 < e.2 := by
      intro hgap
      exact hn (Finset.mem_filter.mpr ⟨he, hgap, hr⟩)
    omega

end Triangulation

/-- Boundary values remain one along EVERY actual FZ mutation path.
This justifies deleting the supplementary boundary labels from the source
exchange products, rather than merely asserting that convention in prose. -/
theorem clusterPath_boundary_one {n : ℕ} (T : Triangulation 0 n)
    (lo hi : ℕ) (hlo : 0 < lo) (q : ℝ) (hq : 0 < q)
    {S' : ClusterState n} (hpath : ClusterPath lo hi q ⟨T,fun _ => 1⟩ S')
    (e : SurfaceEdge) (he : e ∈ S'.1.edges) (hbd : IsBoundaryEdge 0 n e) :
    S'.2 e = 1 := by
  obtain ⟨z,hz,hqz,V,hinit,hpos,hval⟩ := T.exists_positive_normalized_realization hlo q hq
  have hx : ∀ e ∈ T.edges, (1 : ℝ) = normalizedPlucker V lo hi z e.1 e.2 := by
    intro e he
    exact (hinit e.1 e.2 he).symm
  have hall := clusterPath_coherent V q z hqz hpos hpath hx
  have hinitial : e ∈ T.edges := by
    rcases hbd with hr | hadj
    · rw [hr]
      exact T.root_mem_edges
    · rcases e with ⟨i,j⟩
      have hb := S'.1.mem_edges_bounds he
      have hj : j = i + 1 := hadj
      subst j
      exact T.adjacent_mem_edges i (by omega) (by omega)
  exact (hall e he).trans (hinit e.1 e.2 hinitial)

/-- Literal exchange products on reachable states equal the products over
only the mutable columns used in the published cluster-algebra definition. -/
theorem clusterPath_exchange_mutable_only {n : ℕ} (T : Triangulation 0 n)
    (lo hi : ℕ) (hlo : 0 < lo) (q : ℝ) (hq : 0 < q)
    {S' : ClusterState n} (hpath : ClusterPath lo hi q ⟨T,fun _ => 1⟩ S')
    (r : ℤ) (k : SurfaceEdge) :
    clusterExchangeValue S'.1.edges S'.1.adjacency r q S'.2 k =
      clusterExchangeValue S'.1.mutableEdges S'.1.adjacency r q S'.2 k := by
  apply clusterExchangeValue_restrict _ _ S'.1.mutableEdges_subset
  intro e he hn
  exact clusterPath_boundary_one T lo hi hlo q hq hpath e he
    (S'.1.boundary_of_not_mutable e he hn)

end KLL
