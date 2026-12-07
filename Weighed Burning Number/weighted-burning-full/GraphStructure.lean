import Counterexample
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The actual finite simple graph in Definition 3, including its tree,
cardinality, degree, and ordinary closed-neighborhood assertions. -/

namespace VertexWeightedBurning

instance : Fintype LocalPos :=
  ⟨{.v1, .u1, .c, .u2, .v2}, by intro p; cases p <;> simp⟩

namespace Structure

open Finset

/-- The graph in the manuscript, with exactly the core adjacency relation. -/
def T (m : ℕ) : SimpleGraph (Vertex m) where
  Adj := adj m
  symm := ⟨fun _ _ => adj_symm⟩
  loopless := ⟨adj_irrefl⟩

instance (m : ℕ) : DecidableRel (T m).Adj := fun _ _ => inferInstanceAs (Decidable (_ = true))

@[simp] theorem T_adj {m : ℕ} (x y : Vertex m) : (T m).Adj x y ↔ adj m x y := Iff.rfl

@[simp] theorem localPos_card : Fintype.card LocalPos = 5 := by decide

theorem vertex_card (m : ℕ) : Fintype.card (Vertex m) = 5 * m := by
  simp [Vertex, Fintype.card_prod, Nat.mul_comm]

def noncenters (m : ℕ) : Finset (Vertex m) := univ.filter (fun x => x.2 ≠ .c)

@[simp] theorem mem_noncenters {m : ℕ} (x : Vertex m) : x ∈ noncenters m ↔ x.2 ≠ .c := by
  simp [noncenters]

theorem noncenters_eq (m : ℕ) : noncenters m =
    (univ : Finset (Fin m)) ×ˢ {.v1, .u1, .u2, .v2} := by
  ext ⟨i, p⟩
  cases p <;> simp

theorem noncenter_card (m : ℕ) : (noncenters m).card = 4 * m := by
  rw [noncenters_eq, card_product]
  simp [Nat.mul_comm]

/-- Convert a core walk without changing any of its vertices or edges. -/
def walkFromCore {m : ℕ} : {x y : Vertex m} → Walk m x y → (T m).Walk x y
  | _, _, .nil _ => .nil
  | _, _, .cons h p => .cons h (walkFromCore p)

theorem connected {m : ℕ} (hm : 0 < m) : (T m).Connected := by
  refine { preconnected := ?_, nonempty := ⟨(⟨0, hm⟩, .c)⟩ }
  intro x y
  rcases t_connected hm x y with ⟨p⟩
  exact ⟨walkFromCore p⟩

theorem neighbor_v1 {m : ℕ} (i : Fin m) :
    (T m).neighborFinset (i, .v1) = {(i, .u1)} := by
  ext ⟨j, p⟩
  rw [SimpleGraph.mem_neighborFinset]
  by_cases h : i = j
  · subst j; cases p <;> simp [T, adj, adjB]
  · cases p <;> simp [T, adj, adjB, h, Ne.symm h]

theorem neighbor_v2 {m : ℕ} (i : Fin m) :
    (T m).neighborFinset (i, .v2) = {(i, .u2)} := by
  ext ⟨j, p⟩
  rw [SimpleGraph.mem_neighborFinset]
  by_cases h : i = j
  · subst j; cases p <;> simp [T, adj, adjB]
  · cases p <;> simp [T, adj, adjB, h, Ne.symm h]

theorem neighbor_u1 {m : ℕ} (i : Fin m) :
    (T m).neighborFinset (i, .u1) = {(i, .v1), (i, .c)} := by
  ext ⟨j, p⟩
  rw [SimpleGraph.mem_neighborFinset]
  by_cases h : i = j
  · subst j; cases p <;> simp [T, adj, adjB]
  · cases p <;> simp [T, adj, adjB, h, Ne.symm h]

theorem neighbor_u2 {m : ℕ} (i : Fin m) :
    (T m).neighborFinset (i, .u2) = {(i, .c), (i, .v2)} := by
  ext ⟨j, p⟩
  rw [SimpleGraph.mem_neighborFinset]
  by_cases h : i = j
  · subst j; cases p <;> simp [T, adj, adjB]
  · cases p <;> simp [T, adj, adjB, h, Ne.symm h]

@[simp] theorem degree_v1 {m : ℕ} (i : Fin m) : (T m).degree (i, .v1) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbor_v1, card_singleton]

@[simp] theorem degree_v2 {m : ℕ} (i : Fin m) : (T m).degree (i, .v2) = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbor_v2, card_singleton]

@[simp] theorem degree_u1 {m : ℕ} (i : Fin m) : (T m).degree (i, .u1) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbor_u1]
  simp

@[simp] theorem degree_u2 {m : ℕ} (i : Fin m) : (T m).degree (i, .u2) = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbor_u2]
  simp

theorem center_adj {m : ℕ} (i j : Fin m) :
    (T m).Adj (i, .c) (j, .c) ↔ (SimpleGraph.pathGraph m).Adj i j := by
  by_cases h : i = j
  · subst j; simp [T]
  · simp [T, adj, adjB, h, SimpleGraph.pathGraph_adj]

theorem neighbor_center {m : ℕ} (i : Fin m) :
    (T m).neighborFinset (i, .c) = {(i, .u1), (i, .u2)} ∪
      ((SimpleGraph.pathGraph m).neighborFinset i).image (fun j => (j, LocalPos.c)) := by
  ext ⟨j, p⟩
  rw [SimpleGraph.mem_neighborFinset]
  by_cases h : i = j
  · subst j; cases p <;> simp [T, adj, adjB, SimpleGraph.pathGraph_adj]
  · cases p <;> simp [T, adj, adjB, h, Ne.symm h, SimpleGraph.pathGraph_adj]

theorem degree_center {m : ℕ} (i : Fin m) :
    (T m).degree (i, .c) = 2 + (SimpleGraph.pathGraph m).degree i := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbor_center, card_union_of_disjoint]
  · rw [card_image_of_injective _ (by intro a b h; exact congrArg Prod.fst h)]
    simp [SimpleGraph.card_neighborFinset_eq_degree]
  · simp [Finset.disjoint_left]

theorem path_degree_le_two {m : ℕ} (i : Fin m) :
    (SimpleGraph.pathGraph m).degree i ≤ 2 := by
  calc
    (SimpleGraph.pathGraph m).degree i =
        (((SimpleGraph.pathGraph m).neighborFinset i).image Fin.val).card := by
      rw [card_image_of_injective _ Fin.val_injective]
      rfl
    _ ≤ ({i.val - 1, i.val + 1} : Finset ℕ).card := by
      apply card_le_card
      intro k hk
      rcases mem_image.mp hk with ⟨j, hj, rfl⟩
      have ha := (SimpleGraph.mem_neighborFinset _ _ _).mp hj
      rw [SimpleGraph.pathGraph_adj] at ha
      simp only [mem_insert, mem_singleton]
      omega
    _ ≤ 2 := card_le_two

theorem degree_le_four {m : ℕ} (x : Vertex m) : (T m).degree x ≤ 4 := by
  rcases x with ⟨i, p⟩
  cases p <;> simp only [degree_v1, degree_u1, degree_center, degree_u2, degree_v2]
    <;> have h := path_degree_le_two i <;> omega

theorem maxDegree_le_four (m : ℕ) : (T m).maxDegree ≤ 4 :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ _ degree_le_four

theorem degree_center_one {m : ℕ} (hm : 3 ≤ m) :
    (T m).degree (⟨1, by omega⟩, .c) = 4 := by
  rw [degree_center]
  have hn : (SimpleGraph.pathGraph m).neighborFinset ⟨1, by omega⟩ =
      {(⟨0, by omega⟩ : Fin m), ⟨2, by omega⟩} := by
    ext j
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
    simp only [mem_insert, mem_singleton, Fin.ext_iff]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hn]
  simp

theorem maxDegree_eq_four {m : ℕ} (hm : 3 ≤ m) : (T m).maxDegree = 4 := by
  apply Nat.le_antisymm (maxDegree_le_four m)
  have h := (T m).degree_le_maxDegree (⟨1, by omega⟩, .c)
  rwa [degree_center_one hm] at h

theorem sum_localPos (f : LocalPos → ℕ) :
    ∑ p, f p = f .v1 + f .u1 + f .c + f .u2 + f .v2 := by
  change ({.v1, .u1, .c, .u2, .v2} : Finset LocalPos).sum f = _
  simp [add_assoc]

theorem path_degree_sum {m : ℕ} (hm : 0 < m) :
    ∑ i : Fin m, (SimpleGraph.pathGraph m).degree i = 2 * (m - 1) := by
  have ht := SimpleGraph.isTree_pathGraph.mpr (show m ≠ 0 by omega)
  have he := ht.card_edgeFinset
  have hd := (SimpleGraph.pathGraph m).sum_degrees_eq_twice_card_edges
  simp only [Fintype.card_fin] at he
  omega

theorem degree_sum {m : ℕ} (hm : 0 < m) :
    ∑ x : Vertex m, (T m).degree x = 8 * m + 2 * (m - 1) := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_localPos, degree_v1, degree_u1, degree_center, degree_u2, degree_v2]
  have h : (fun i : Fin m => 1 + 2 + (2 + (SimpleGraph.pathGraph m).degree i) + 2 + 1) =
      (fun i : Fin m => 8 + (SimpleGraph.pathGraph m).degree i) := by
    funext i
    omega
  rw [h, sum_add_distrib, path_degree_sum hm]
  simp [Nat.mul_comm]

theorem edge_card {m : ℕ} (hm : 0 < m) : (T m).edgeFinset.card = 5 * m - 1 := by
  have hd := (T m).sum_degrees_eq_twice_card_edges
  rw [degree_sum hm] at hd
  omega

theorem edge_card_construction {m : ℕ} (hm : 0 < m) :
    (T m).edgeFinset.card = 4 * m + (m - 1) := by
  rw [edge_card hm]
  omega

theorem isTree {m : ℕ} (hm : 0 < m) : (T m).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨connected hm, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    Nat.card_eq_fintype_card, vertex_card, edge_card hm]
  omega

/-- The four noncenters of a block. -/
def blockNoncenters {m : ℕ} (i : Fin m) : Finset (Vertex m) :=
  {(i, .v1), (i, .u1), (i, .u2), (i, .v2)}

theorem blockNoncenters_card {m : ℕ} (i : Fin m) : (blockNoncenters i).card = 4 := by
  simp [blockNoncenters]

theorem blockNoncenters_pairwise_disjoint (m : ℕ) :
    Pairwise (fun i j : Fin m => Disjoint (blockNoncenters i) (blockNoncenters j)) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro x hxi hxj
  have hi : x.1 = i := by
    simp only [blockNoncenters, mem_insert, mem_singleton] at hxi
    rcases hxi with h | h | h | h <;> rw [h]
  have hj : x.1 = j := by
    simp only [blockNoncenters, mem_insert, mem_singleton] at hxj
    rcases hxj with h | h | h | h <;> rw [h]
  exact hij (hi.symm.trans hj)

theorem noncenters_biUnion (m : ℕ) :
    noncenters m = univ.biUnion (fun i : Fin m => blockNoncenters i) := by
  ext ⟨i, p⟩
  cases p <;> simp [blockNoncenters]

/-- The two noncenters in a vertex's closed neighborhood. -/
def closedNoncenterPair {m : ℕ} (x : Vertex m) : Finset (Vertex m) :=
  match x.2 with
  | .v1 | .u1 => {(x.1, .v1), (x.1, .u1)}
  | .c => {(x.1, .u1), (x.1, .u2)}
  | .u2 | .v2 => {(x.1, .u2), (x.1, .v2)}

theorem closed_noncenters_eq {m : ℕ} (x : Vertex m) :
    insert x ((T m).neighborFinset x) ∩ noncenters m = closedNoncenterPair x := by
  rcases x with ⟨i, p⟩
  ext ⟨j, q⟩
  simp only [mem_inter, mem_insert, SimpleGraph.mem_neighborFinset, mem_noncenters]
  by_cases h : i = j
  · subst j
    cases p <;> cases q <;> simp [T, adj, adjB, closedNoncenterPair]
  · cases p <;> cases q <;>
      simp [T, adj, adjB, closedNoncenterPair, h, Ne.symm h]

/-- Lemma 4, stated as the cardinality of the actual closed-neighborhood intersection. -/
theorem closed_noncenter_card {m : ℕ} (x : Vertex m) :
    (insert x ((T m).neighborFinset x) ∩ noncenters m).card = 2 := by
  rw [closed_noncenters_eq]
  rcases x with ⟨i, p⟩
  cases p <;> simp [closedNoncenterPair]

#print axioms isTree
#print axioms maxDegree_eq_four
#print axioms closed_noncenter_card

end Structure
end VertexWeightedBurning
