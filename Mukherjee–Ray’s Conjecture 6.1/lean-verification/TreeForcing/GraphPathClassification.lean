import TreeForcing.GraphSemantics
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

namespace TreeForcing

universe u

open SimpleGraph

private theorem degree_induce_le {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] (v : S) :
    (G.induce S).degree v ≤ G.degree v.val := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_le_of_injective
    (fun w : (G.induce S).neighborSet v =>
      (⟨w.val.val, w.property⟩ : G.neighborSet v.val))
    (by
      intro x y heq
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : G.neighborSet v.val => z.val) heq)

private theorem degree_induce_delete_adj_le_one {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V}
    (hab : G.Adj a b) (hb : G.degree b ≤ 2) :
    (G.induce ({a}ᶜ : Set V)).degree ⟨b, hab.ne'⟩ ≤ 1 := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  apply Fintype.card_le_one_iff_subsingleton.mpr
  constructor
  intro x y
  apply Subtype.ext
  apply Subtype.ext
  by_contra hxy
  have hxa : x.val.val ≠ a := x.val.property
  have hya : y.val.val ≠ a := y.val.property
  have hsub : ({a, x.val.val, y.val.val} : Finset V) ⊆ G.neighborFinset b := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · simpa only [SimpleGraph.mem_neighborFinset] using hab.symm
    · simpa only [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborSet,
        SimpleGraph.induce_adj] using x.property
    · simpa only [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborSet,
        SimpleGraph.induce_adj] using y.property
  have hc := Finset.card_le_card hsub
  have hc' : 3 ≤ G.degree b := by
    simpa [hxa, hya, Ne.symm hxa, Ne.symm hya, hxy,
      SimpleGraph.card_neighborFinset_eq_degree] using hc
  omega

private theorem rooted_path_aux :
    ∀ n : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.Connected →
      (∀ v, G.degree v ≤ 2) → ∀ a : V, G.degree a ≤ 1 →
      ∃ (b : V) (q : G.Walk a b), q.IsPath ∧ ∀ x, x ∈ q.support := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G _ hn hG hdeg a ha
    classical
    by_cases hsub : Subsingleton V
    · letI := hsub
      refine ⟨a, .nil, by simp, ?_⟩
      intro x
      have hx : x = a := Subsingleton.elim _ _
      simp [hx]
    · letI : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
      have hapos := hG.preconnected.degree_pos_of_nontrivial a
      have hadeg : G.degree a = 1 := by omega
      obtain ⟨b, hab⟩ := (G.degree_pos_iff_exists_adj a).mp hapos
      let S : Set V := {a}ᶜ
      let K : SimpleGraph S := G.induce S
      let b' : S := ⟨b, hab.ne'⟩
      have hK : K.Connected := hG.induce_compl_singleton_of_degree_eq_one hadeg
      have hKdeg : ∀ v, K.degree v ≤ 2 := by
        intro v
        exact le_trans (degree_induce_le G S v) (hdeg v.val)
      have hb' : K.degree b' ≤ 1 := degree_induce_delete_adj_le_one G hab (hdeg b)
      have hlt : Fintype.card S < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := a) (by simp [S])
      obtain ⟨c, q, hq, hcover⟩ :=
        ih (Fintype.card S) hlt S K rfl hK hKdeg b' hb'
      let f : K →g G :=
        { toFun := Subtype.val
          map_rel' := fun h => h }
      have hqmap : (q.map f).IsPath := hq.map Subtype.val_injective
      have haout : a ∉ (q.map f).support := by
        intro hm
        rw [Walk.support_map] at hm
        obtain ⟨x, _, hx⟩ := List.mem_map.mp hm
        have hx' : x.val ≠ a := x.property
        exact hx' hx
      refine ⟨c.val, (q.map f).cons hab, hqmap.cons haout, ?_⟩
      intro x
      by_cases hx : x = a
      · subst x
        simp
      · apply List.mem_cons.mpr
        right
        rw [Walk.support_map]
        exact List.mem_map.mpr ⟨⟨x, hx⟩, hcover ⟨x, hx⟩, rfl⟩

/-- A finite connected graph of maximum degree two is a path starting at
any specified vertex of degree at most one. -/
theorem rooted_path_of_degree_le_two {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ 2) (a : V) (ha : G.degree a ≤ 1) :
    ∃ (b : V) (q : G.Walk a b), q.IsPath ∧ ∀ x, x ∈ q.support :=
  rooted_path_aux (Fintype.card V) V G rfl hG hdeg a ha

theorem rooted_hamiltonian_of_degree_le_two {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hdeg : ∀ v, G.degree v ≤ 2) (a : V) (ha : G.degree a ≤ 1) :
    ∃ (b : V) (q : G.Walk a b), q.IsHamiltonian := by
  obtain ⟨b, q, hq, hcover⟩ := rooted_path_of_degree_le_two G hG hdeg a ha
  exact ⟨b, q, hq.isHamiltonian_iff.mpr hcover⟩

theorem hamiltonian_spanningCoe_eq {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} {q : G.Walk a b}
    (hG : G.IsAcyclic) (hq : q.IsHamiltonian) : q.toSubgraph.spanningCoe = G := by
  classical
  have hspan : q.toSubgraph.IsSpanning := fun v =>
    q.mem_verts_toSubgraph.mpr (hq.mem_support v)
  let Q := q.toSubgraph.spanningCoe
  have hQle : Q ≤ G := q.toSubgraph.spanningCoe_le
  have hQconn : Q.Connected :=
    (q.toSubgraph.spanningCoeEquivCoeOfSpanning hspan).connected_iff.mpr
      q.toSubgraph_connected.coe
  have hQt : Q.IsTree := ⟨hQconn, hG.anti hQle⟩
  have hGt : G.IsTree := ⟨hq.connected, hG⟩
  have hcardQ := hQt.card_edgeFinset
  have hcardG := hGt.card_edgeFinset
  apply SimpleGraph.edgeFinset_inj.mp
  apply Finset.eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono hQle)
  omega

/-- An acyclic graph with a Hamiltonian path has exactly its consecutive
path edges.  The resulting isomorphism sends index zero to the path start. -/
noncomputable def hamiltonianPathGraphIso {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} {q : G.Walk a b}
    (hG : G.IsAcyclic) (hq : q.IsHamiltonian) : pathGraph (q.length + 1) ≃g G := by
  have hspan : q.toSubgraph.IsSpanning := fun v =>
    q.mem_verts_toSubgraph.mpr (hq.mem_support v)
  have heq := hamiltonian_spanningCoe_eq hG hq
  let e : q.toSubgraph.spanningCoe ≃g G :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by
        intro v w
        change G.Adj v w ↔ q.toSubgraph.spanningCoe.Adj v w
        rw [heq] }
  exact e.comp ((q.toSubgraph.spanningCoeEquivCoeOfSpanning hspan).symm.comp
    hq.isPath.pathGraphIsoToSubgraph)

@[simp] theorem hamiltonianPathGraphIso_zero {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a b : V} {q : G.Walk a b}
    (hG : G.IsAcyclic) (hq : q.IsHamiltonian) :
    hamiltonianPathGraphIso hG hq 0 = a := by
  change q.support[0] = a
  exact q.support_getElem_zero

theorem rooted_pathGraphIso_of_degree_le_two {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (hdeg : ∀ v, G.degree v ≤ 2) (a : V) (ha : G.degree a ≤ 1) :
    ∃ (n : ℕ) (hn : 0 < n) (e : pathGraph n ≃g G), e ⟨0, hn⟩ = a := by
  obtain ⟨b, q, hq⟩ := rooted_hamiltonian_of_degree_le_two G hG.connected hdeg a ha
  exact ⟨q.length + 1, by omega, hamiltonianPathGraphIso hG.isAcyclic hq,
    hamiltonianPathGraphIso_zero hG.isAcyclic hq⟩

/-- Rooted finite path coordinates, indexed by the actual number of vertices. -/
theorem rooted_pathGraphIso_card {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (hdeg : ∀ v, G.degree v ≤ 2) (a : V) (ha : G.degree a ≤ 1) :
    ∃ e : G ≃g pathGraph (Fintype.card V), (e a).val = 0 := by
  obtain ⟨n, hn, e, hstart⟩ := rooted_pathGraphIso_of_degree_le_two G hG hdeg a ha
  have hncard : n = Fintype.card V := by simpa only [Fintype.card_fin] using e.card_eq
  subst n
  refine ⟨e.symm, ?_⟩
  have hroot : e.symm a = ⟨0, hn⟩ := by
    rw [← hstart]
    exact e.symm_apply_apply _
  exact congrArg Fin.val hroot

end TreeForcing
