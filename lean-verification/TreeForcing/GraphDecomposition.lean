import TreeForcing.TreeStructure
import TreeForcing.GraphArms
import TreeForcing.GraphPathClassification

/-!
Structural lemmas for the branch span of an ordinary finite tree.
The arbitrary-tree arm-coordinate classification is a separate theorem;
none is assumed or postulated in this file.
-/

namespace TreeForcing

open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem branch_mem_branchCore {v : V} (hv : 3 ≤ G.degree v) : v ∈ branchCore G := by
  exact ⟨v, v, hv, hv, .nil, by simp, by simp⟩

theorem degree_le_two_of_not_mem_branchCore {v : V} (hv : v ∉ branchCore G) :
    G.degree v ≤ 2 := by
  by_contra h
  exact hv (branch_mem_branchCore (by omega))

/-- The span of a nonempty branch set is genuinely induced-connected. -/
theorem branchCore_connected (hG : G.Connected) {b : V} (hb : 3 ≤ G.degree b) :
    (G.induce (branchCore G)).Connected := by
  classical
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨b, branch_mem_branchCore hb⟩, ?_⟩
  intro x
  rcases x with ⟨x, hx⟩
  obtain ⟨u, w, hu, hw, q, hq, hxq⟩ := hx
  obtain ⟨r, hr⟩ := hG.exists_isPath b u
  have hrCore : ∀ z ∈ r.support, z ∈ branchCore G := by
    intro z hz
    exact ⟨b, u, hb, hu, r, hr, hz⟩
  have hqCore : ∀ z ∈ (q.takeUntil x hxq).support, z ∈ branchCore G := by
    intro z hz
    exact ⟨u, w, hu, hw, q, hq, q.support_takeUntil_subset_support hxq hz⟩
  exact (r.induce (branchCore G) hrCore).reachable.trans
    (q.takeUntil x hxq |>.induce (branchCore G) hqCore).reachable

/-- In a forest, the branch span contains the path between any two of its vertices. -/
theorem branchCore_path_closed (hG : G.IsAcyclic) (hconn : G.Connected)
    {b : V} (hb : 3 ≤ G.degree b) {u w : V}
    (hu : u ∈ branchCore G) (hw : w ∈ branchCore G)
    (q : G.Walk u w) (hq : q.IsPath) : ∀ z ∈ q.support, z ∈ branchCore G :=
  path_support_subset_of_induce_connected hG (branchCore_connected hconn hb) hu hw q hq

/-- One component outside the core cannot attach at two distinct edges. -/
theorem branchCore_attachment_unique (hG : G.IsTree)
    {base : V} (hbase : 3 ≤ G.degree base)
    {u v a b : V} (hu : u ∈ branchCore G) (hv : v ∈ branchCore G)
    (ha : a ∉ branchCore G) (hb : b ∉ branchCore G)
    (hua : G.Adj u a) (hvb : G.Adj v b)
    (q : G.Walk a b) (hq : q.IsPath)
    (hout : ∀ z ∈ q.support, z ∉ branchCore G) : u = v ∧ a = b := by
  classical
  have hunot : u ∉ q.support := fun h => hout u h hu
  have hvnot : v ∉ q.support := fun h => hout v h hv
  have huv : u = v := by
    by_contra huv
    have hvfresh : v ∉ (q.cons hua).support := by
      simp only [Walk.support_cons, List.mem_cons, not_or]
      exact ⟨Ne.symm huv, hvnot⟩
    have hfull : ((q.cons hua).concat hvb.symm).IsPath :=
      (hq.cons hunot).concat hvfresh hvb.symm
    have haCore := branchCore_path_closed hG.isAcyclic hG.connected hbase hu hv
      ((q.cons hua).concat hvb.symm) hfull a (by simp)
    exact ha haCore
  subst v
  have haa : AvoidsReachable G u a a := AvoidsReachable.refl hua.ne'
  have hab : AvoidsReachable G u a b := ⟨q, hunot⟩
  exact ⟨rfl, neighbor_unique_of_avoids hG.isAcyclic hua hvb haa hab⟩

/-- Following an actual walk toward a set identifies its first attachment edge. -/
theorem exists_attachment_along_walk (C : Set V) :
    ∀ {a b : V}, G.Walk a b → a ∉ C → b ∈ C →
      ∃ (u v : V), u ∈ C ∧ v ∉ C ∧ G.Adj u v ∧
        ∃ r : G.Walk a v, ∀ z ∈ r.support, z ∉ C := by
  classical
  intro a b q
  induction q with
  | nil =>
      intro ha hb
      exact (ha hb).elim
  | @cons a a' b haa' q ih =>
      intro ha hb
      by_cases ha' : a' ∈ C
      · exact ⟨a', a, ha', ha, haa'.symm, .nil, by simpa using ha⟩
      · obtain ⟨u, v, hu, hv, huv, r, hr⟩ := ih ha' hb
        refine ⟨u, v, hu, hv, huv, r.cons haa', ?_⟩
        intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ha
        · exact hr z hz

/-- Every vertex outside a nonempty core lies in a component with a core attachment. -/
theorem branchCore_attachment_exists (hG : G.Connected)
    {base : V} (hbase : 3 ≤ G.degree base) {a : V} (ha : a ∉ branchCore G) :
    ∃ (u v : V), u ∈ branchCore G ∧ v ∉ branchCore G ∧ G.Adj u v ∧
      ∃ r : G.Walk a v, ∀ z ∈ r.support, z ∉ branchCore G := by
  obtain ⟨q⟩ := hG a base
  exact exists_attachment_along_walk (branchCore G) q ha (branch_mem_branchCore hbase)

def outsideCoreGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    SimpleGraph {v : V // v ∉ branchCore G} := G.induce ((branchCore G)ᶜ)

noncomputable instance branchCoreFintype : Fintype (branchCore G) := Fintype.ofFinite _

noncomputable instance outsideComponentFintype :
    Fintype (outsideCoreGraph G).ConnectedComponent := Fintype.ofFinite _

instance outsideCoreDecidableAdj : DecidableRel (outsideCoreGraph G).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x.val y.val))

noncomputable instance componentFintype (c : (outsideCoreGraph G).ConnectedComponent) :
    Fintype c := Fintype.ofFinite c

instance componentDecidableAdj (c : (outsideCoreGraph G).ConnectedComponent) :
    DecidableRel c.toSimpleGraph.Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x.val.val y.val.val))

structure CoreAttachment (c : (outsideCoreGraph G).ConnectedComponent) where
  core : branchCore G
  root : c
  adjacent : G.Adj core.val root.val.val

theorem component_attachment_exists (hG : G.Connected)
    {base : V} (hbase : 3 ≤ G.degree base)
    (c : (outsideCoreGraph G).ConnectedComponent) : Nonempty (CoreAttachment c) := by
  classical
  obtain ⟨a, ha⟩ := c.nonempty_supp
  obtain ⟨u, v, hu, hv, huv, r, hr⟩ :=
    branchCore_attachment_exists hG hbase a.property
  have hrK : (outsideCoreGraph G).Reachable a ⟨v, hv⟩ :=
    ⟨r.induce ((branchCore G)ᶜ) hr⟩
  have hvComp : (⟨v, hv⟩ : {v : V // v ∉ branchCore G}) ∈ c.supp := by
    apply (c.mem_supp_iff _).mpr
    exact (ConnectedComponent.sound hrK).symm.trans ((c.mem_supp_iff _).mp ha)
  exact ⟨⟨⟨u, hu⟩, ⟨⟨v, hv⟩, hvComp⟩, huv⟩⟩

noncomputable def componentAttachment (hG : G.Connected)
    {base : V} (hbase : 3 ≤ G.degree base)
    (c : (outsideCoreGraph G).ConnectedComponent) : CoreAttachment c :=
  Classical.choice (component_attachment_exists hG hbase c)

/-- The core edge selected for an outside component is its only core edge. -/
theorem component_attachment_unique (hG : G.IsTree)
    {base : V} (hbase : 3 ≤ G.degree base)
    (c : (outsideCoreGraph G).ConnectedComponent)
    (A B : CoreAttachment c) : A.core = B.core ∧ A.root = B.root := by
  classical
  obtain ⟨r, hr⟩ := c.connected_toSimpleGraph.exists_isPath A.root B.root
  let f : c.toSimpleGraph →g G :=
    ⟨fun x => x.val.val, fun h => h⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Subtype.ext h)
  have hpath : (r.map f).IsPath := hr.map hf
  have hout : ∀ z ∈ (r.map f).support, z ∉ branchCore G := by
    intro z hz
    rw [Walk.support_map] at hz
    obtain ⟨x, _, hx⟩ := List.mem_map.mp hz
    exact hx ▸ x.val.property
  have heq := branchCore_attachment_unique hG hbase A.core.property B.core.property
    A.root.val.property B.root.val.property A.adjacent B.adjacent (r.map f) hpath hout
  exact ⟨Subtype.ext heq.1, Subtype.ext (Subtype.ext heq.2)⟩

theorem component_core_adj_iff (hG : G.IsTree)
    {base : V} (hbase : 3 ≤ G.degree base)
    (c : (outsideCoreGraph G).ConnectedComponent) (A : CoreAttachment c)
    (u : branchCore G) (x : c) :
    G.Adj u.val x.val.val ↔ u = A.core ∧ x = A.root := by
  constructor
  · intro h
    exact component_attachment_unique hG hbase c ⟨u, x, h⟩ A
  · rintro ⟨rfl, rfl⟩
    exact A.adjacent

theorem component_eq_of_adj
    (c d : (outsideCoreGraph G).ConnectedComponent) (x : c) (y : d)
    (hxy : G.Adj x.val.val y.val.val) : c = d := by
  have hK : (outsideCoreGraph G).Adj x.val y.val := hxy
  exact ((c.mem_supp_iff _).mp x.property).symm.trans
    ((ConnectedComponent.sound hK.reachable).trans ((d.mem_supp_iff _).mp y.property))

theorem component_adj_iff (c : (outsideCoreGraph G).ConnectedComponent) (x y : c) :
    G.Adj x.val.val y.val.val ↔ c.toSimpleGraph.Adj x y := Iff.rfl

theorem component_path_core_adj_iff (hG : G.IsTree)
    {base : V} (hbase : 3 ≤ G.degree base)
    (c : (outsideCoreGraph G).ConnectedComponent) (A : CoreAttachment c)
    (e : c.toSimpleGraph ≃g pathGraph (Fintype.card c))
    (he : (e A.root).val = 0)
    (u : branchCore G) (k : Fin (Fintype.card c)) :
    G.Adj u.val (e.symm k).val.val ↔ u = A.core ∧ k.val = 0 := by
  rw [component_core_adj_iff hG hbase c A u (e.symm k)]
  constructor
  · rintro ⟨hu, hx⟩
    refine ⟨hu, ?_⟩
    have hh := congrArg (fun x : c => (e x).val) hx
    simpa only [RelIso.apply_symm_apply] using hh.trans he
  · rintro ⟨hu, hk⟩
    refine ⟨hu, ?_⟩
    apply e.injective
    apply Fin.ext
    simpa only [RelIso.apply_symm_apply] using hk.trans he.symm

theorem component_path_adj_iff (c : (outsideCoreGraph G).ConnectedComponent)
    (e : c.toSimpleGraph ≃g pathGraph (Fintype.card c))
    (k l : Fin (Fintype.card c)) :
    G.Adj (e.symm k).val.val (e.symm l).val.val ↔
      k.val + 1 = l.val ∨ l.val + 1 = k.val := by
  change c.toSimpleGraph.Adj (e.symm k) (e.symm l) ↔ _
  rw [e.symm.map_adj_iff]
  exact pathGraph_adj

theorem degree_le_of_graphEmbedding {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (f : G ↪g H) (v : V) :
    G.degree v ≤ H.degree (f v) := by
  classical
  rw [← G.card_neighborSet_eq_degree, ← H.card_neighborSet_eq_degree]
  exact Fintype.card_le_of_embedding (f.mapNeighborSet v)

noncomputable def componentEmbedding (c : (outsideCoreGraph G).ConnectedComponent) :
    c.toSimpleGraph ↪g G where
  toFun x := x.val.val
  inj' := by intro x y h; exact Subtype.ext (Subtype.ext h)
  map_rel_iff' := Iff.rfl

theorem component_degree_le_two (c : (outsideCoreGraph G).ConnectedComponent)
    (x : c) : c.toSimpleGraph.degree x ≤ 2 := by
  classical
  exact (degree_le_of_graphEmbedding (componentEmbedding c) x).trans
    (degree_le_two_of_not_mem_branchCore x.val.property)

theorem component_isTree (hG : G.IsAcyclic)
    (c : (outsideCoreGraph G).ConnectedComponent) : c.toSimpleGraph.IsTree :=
  (hG.induce _).isTree_connectedComponent c

/-- The vertex incident to the sole core edge is an endpoint inside its component. -/
theorem component_root_degree_le_one
    (c : (outsideCoreGraph G).ConnectedComponent) (A : CoreAttachment c) :
    c.toSimpleGraph.degree A.root ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hax : G.Adj A.root.val.val x.val.val := by
    change c.toSimpleGraph.Adj A.root x
    simpa using hx
  have hay : G.Adj A.root.val.val y.val.val := by
    change c.toSimpleGraph.Adj A.root y
    simpa using hy
  by_contra hxy
  have hxy' : x.val.val ≠ y.val.val := by
    intro h
    exact hxy (Subtype.ext (Subtype.ext h))
  have hcx : A.core.val ≠ x.val.val := by
    intro h
    exact x.val.property (h ▸ A.core.property)
  have hcy : A.core.val ≠ y.val.val := by
    intro h
    exact y.val.property (h ▸ A.core.property)
  have hsub : ({A.core.val, x.val.val, y.val.val} : Finset V) ⊆
      G.neighborFinset A.root.val.val := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · simpa using A.adjacent.symm
    · simpa using hax
    · simpa using hay
  have hcard := Finset.card_le_card hsub
  have hthree : 3 ≤ G.degree A.root.val.val := by
    simpa [hcx, hcy, hxy'] using hcard
  have htwo := degree_le_two_of_not_mem_branchCore A.root.val.property
  omega

end TreeForcing
