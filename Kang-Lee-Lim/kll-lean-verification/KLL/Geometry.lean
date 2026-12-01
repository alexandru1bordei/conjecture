import Mathlib.Tactic

/-!
# Polygon triangulations and their crossing strips

`Triangulation u v` is the usual recursive representation of a triangulation
of the polygon with consecutive vertices `u,u+1,...,v`, rooted at its boundary
edge `(u,v)`. A split records the unique triangle incident to that edge and
the triangulations on its two remaining sides. No lamination or polynomial
condition is part of this datatype.
-/

namespace KLL

/-- A triangulated polygon, rooted at the boundary edge `(u,v)`. -/
inductive Triangulation : ℕ → ℕ → Type where
  | edge (u : ℕ) : Triangulation u (u + 1)
  | split {u v : ℕ} (w : ℕ) (huw : u < w) (hwv : w < v)
      (left : Triangulation u w) (right : Triangulation w v) :
      Triangulation u v

/-- The successive triangles crossed by a chord ending at `b`.

`left` means that the new triangle vertex `w` is to the right of `b`,
so that the outgoing edge replaces the RIGHT endpoint. `right` replaces
the LEFT endpoint. The terminal triangle has third vertex `b` itself.
These inequalities express ordinary nested polygon intervals, without
any assumption about colors, coefficients, or a recurrence word. -/
inductive CrossingStrip (b : ℕ) : ℕ → ℕ → Type where
  | last {u v : ℕ} (hub : u < b) (hbv : b < v) : CrossingStrip b u v
  | left {u v w : ℕ} (hub : u < b) (hbw : b < w) (hwv : w < v)
      (tail : CrossingStrip b u w) : CrossingStrip b u v
  | right {u v w : ℕ} (huw : u < w) (hwb : w < b) (hbv : b < v)
      (tail : CrossingStrip b w v) : CrossingStrip b u v

namespace CrossingStrip

theorem bounds {b u v : ℕ} (s : CrossingStrip b u v) : u < b ∧ b < v := by
  cases s with
  | last hub hbv => exact ⟨hub, hbv⟩
  | left hub hbw hwv tail => exact ⟨hub, by omega⟩
  | right huw hwb hbv tail => exact ⟨by omega, hbv⟩

/-- Actual diagonals crossed by the strip, including its initial edge. -/
def edges {b u v : ℕ} : CrossingStrip b u v → Finset (ℕ × ℕ)
  | .last _ _ => {(u, v)}
  | .left _ _ _ tail => insert (u, v) tail.edges
  | .right _ _ _ tail => insert (u, v) tail.edges

/-- Actual triangles visited by the strip, in increasing vertex order. -/
def triangles {b u v : ℕ} : CrossingStrip b u v → Finset (ℕ × ℕ × ℕ)
  | .last _ _ => {(u, b, v)}
  | @CrossingStrip.left _ _ _ w _ _ _ tail => insert (u, w, v) tail.triangles
  | @CrossingStrip.right _ _ _ w _ _ _ tail => insert (u, w, v) tail.triangles

end CrossingStrip

namespace Triangulation

theorem bounds {u v : ℕ} (T : Triangulation u v) : u < v := by
  cases T with
  | edge u => omega
  | split w huw hwv left right => omega

def edges {u v : ℕ} : Triangulation u v → Finset (ℕ × ℕ)
  | .edge u => {(u, u + 1)}
  | .split _ _ _ left right => insert (u, v) (left.edges ∪ right.edges)

def triangles {u v : ℕ} : Triangulation u v → Finset (ℕ × ℕ × ℕ)
  | .edge _ => ∅
  | .split w _ _ left right => insert (u, w, v) (left.triangles ∪ right.triangles)

@[simp] theorem root_mem_edges {u v : ℕ} (T : Triangulation u v) :
    (u, v) ∈ T.edges := by
  cases T <;> simp [edges]

theorem mem_edges_bounds {u v i j : ℕ} (T : Triangulation u v)
    (hij : (i, j) ∈ T.edges) : u ≤ i ∧ i < j ∧ j ≤ v := by
  induction T with
  | edge u =>
      simp only [edges, Finset.mem_singleton, Prod.mk.injEq] at hij
      omega
  | @split u v w huw hwv left right ihl ihr =>
      simp only [edges, Finset.mem_insert, Finset.mem_union, Prod.mk.injEq] at hij
      rcases hij with hij | hij | hij
      · omega
      · have := ihl hij
        omega
      · have := ihr hij
        omega

/-- Every recorded triangle has all three of its genuine sides in the
triangulation edge set. -/
theorem mem_triangles_edges {a v i j k : ℕ} (T : Triangulation a v)
    (hijk : (i, j, k) ∈ T.triangles) :
    (i, j) ∈ T.edges ∧ (j, k) ∈ T.edges ∧ (i, k) ∈ T.edges := by
  induction T with
  | edge a => simp [triangles] at hijk
  | @split a v w haw hwv left right ihl ihr =>
      simp only [triangles, Finset.mem_insert, Finset.mem_union] at hijk
      rcases hijk with hijk | hijk | hijk
      · cases hijk
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ left.root_mem_edges),
          Finset.mem_insert_of_mem (Finset.mem_union_right _ right.root_mem_edges),
          Finset.mem_insert_self _ _⟩
      · rcases ihl hijk with ⟨hij, hjk, hik⟩
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hij),
          Finset.mem_insert_of_mem (Finset.mem_union_left _ hjk),
          Finset.mem_insert_of_mem (Finset.mem_union_left _ hik)⟩
      · rcases ihr hijk with ⟨hij, hjk, hik⟩
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hij),
          Finset.mem_insert_of_mem (Finset.mem_union_right _ hjk),
          Finset.mem_insert_of_mem (Finset.mem_union_right _ hik)⟩

theorem mem_triangles_bounds {a v i j k : ℕ} (T : Triangulation a v)
    (hijk : (i, j, k) ∈ T.triangles) : a ≤ i ∧ i < j ∧ j < k ∧ k ≤ v := by
  rcases T.mem_triangles_edges hijk with ⟨hij, hjk, _⟩
  have h₁ := T.mem_edges_bounds hij
  have h₂ := T.mem_edges_bounds hjk
  omega

/-- Extract the chord's entire crossing strip from an actual triangulation. -/
noncomputable def crossingStrip {u v : ℕ} (T : Triangulation u v) (b : ℕ)
    (hub : u < b) (hbv : b < v) : CrossingStrip b u v := by
  induction T with
  | edge u => omega
  | @split u v w huw hwv left right ihl ihr =>
      if hbw : b < w then
        exact .left hub hbw hwv (ihl hub hbw)
      else if hbw : b = w then
        subst b
        exact .last huw hwv
      else
        have hwb : w < b := by omega
        exact .right huw hwb hbv (ihr hwb hbv)

theorem crossingStrip_edges_subset {u v : ℕ} (T : Triangulation u v) (b : ℕ)
    (hub : u < b) (hbv : b < v) :
    (T.crossingStrip b hub hbv).edges ⊆ T.edges := by
  induction T with
  | edge u => omega
  | @split u v w huw hwv left right ihl ihr =>
      by_cases hbw : b < w
      · intro e he
        simp only [crossingStrip, dif_pos hbw, CrossingStrip.edges,
          edges, Finset.mem_insert, Finset.mem_union] at he ⊢
        exact he.elim Or.inl (fun h => Or.inr (Or.inl (ihl hub hbw h)))
      · by_cases hbe : b = w
        · subst b
          simp [crossingStrip, edges, CrossingStrip.edges]
        · intro e he
          simp only [crossingStrip, dif_neg hbw, dif_neg hbe, CrossingStrip.edges,
            edges, Finset.mem_insert, Finset.mem_union] at he ⊢
          exact he.elim Or.inl (fun h => Or.inr (Or.inr (ihr (by omega) hbv h)))

theorem crossingStrip_triangles_subset {u v : ℕ} (T : Triangulation u v) (b : ℕ)
    (hub : u < b) (hbv : b < v) :
    (T.crossingStrip b hub hbv).triangles ⊆ T.triangles := by
  induction T with
  | edge u => omega
  | @split u v w huw hwv left right ihl ihr =>
      by_cases hbw : b < w
      · intro e he
        simp only [crossingStrip, dif_pos hbw, CrossingStrip.triangles,
          triangles, Finset.mem_insert, Finset.mem_union] at he ⊢
        exact he.elim Or.inl (fun h => Or.inr (Or.inl (ihl hub hbw h)))
      · by_cases hbe : b = w
        · subst b
          simp [crossingStrip, triangles, CrossingStrip.triangles]
        · intro e he
          simp only [crossingStrip, dif_neg hbw, dif_neg hbe, CrossingStrip.triangles,
            triangles, Finset.mem_insert, Finset.mem_union] at he ⊢
          exact he.elim Or.inl (fun h => Or.inr (Or.inr (ihr (by omega) hbv h)))

/-- The extracted strip contains exactly the triangulation edges whose
endpoints lie on opposite sides of `b` in the current polygon interval. -/
theorem mem_crossingStrip_edges {u v : ℕ} (T : Triangulation u v) (b : ℕ)
    (hub : u < b) (hbv : b < v) (i j : ℕ) :
    (i, j) ∈ (T.crossingStrip b hub hbv).edges ↔
      (i, j) ∈ T.edges ∧ i < b ∧ b < j := by
  induction T with
  | edge u => omega
  | @split u v w huw hwv left right ihl ihr =>
      by_cases hbw : b < w
      · simp only [crossingStrip, dif_pos hbw, CrossingStrip.edges,
          edges, Finset.mem_insert, Finset.mem_union]
        change ((i, j) = (u, v) ∨
          (i, j) ∈ (left.crossingStrip b hub hbw).edges) ↔ _
        rw [ihl hub hbw]
        constructor
        · rintro (h | ⟨h, hib, hbj⟩)
          · cases h
            exact ⟨Or.inl rfl, hub, hbv⟩
          · exact ⟨Or.inr (Or.inl h), hib, hbj⟩
        · rintro ⟨h | h | h, hib, hbj⟩
          · exact Or.inl h
          · exact Or.inr ⟨h, hib, hbj⟩
          · have := right.mem_edges_bounds h
            omega
      · by_cases hbe : b = w
        · subst b
          simp only [crossingStrip, lt_self_iff_false, dite_false, dite_true,
            CrossingStrip.edges, edges, Finset.mem_singleton, Finset.mem_insert,
            Finset.mem_union]
          constructor
          · intro h
            cases h
            exact ⟨Or.inl rfl, huw, hwv⟩
          · rintro ⟨h | h | h, hiw, hwj⟩
            · exact h
            · have := left.mem_edges_bounds h
              omega
            · have := right.mem_edges_bounds h
              omega
        · have hwb : w < b := by omega
          simp only [crossingStrip, dif_neg hbw, dif_neg hbe, CrossingStrip.edges,
            edges, Finset.mem_insert, Finset.mem_union]
          change ((i, j) = (u, v) ∨
            (i, j) ∈ (right.crossingStrip b hwb hbv).edges) ↔ _
          rw [ihr hwb hbv]
          constructor
          · rintro (h | ⟨h, hib, hbj⟩)
            · cases h
              exact ⟨Or.inl rfl, hub, hbv⟩
            · exact ⟨Or.inr (Or.inr h), hib, hbj⟩
          · rintro ⟨h | h | h, hib, hbj⟩
            · exact Or.inl h
            · have := left.mem_edges_bounds h
              omega
            · exact Or.inr ⟨h, hib, hbj⟩

end Triangulation

/-- The actual chord from the root vertex `a` to `b`: it either belongs
to the triangulation already, or has a first crossed edge strictly away
from `a`, followed by its complete crossing strip. -/
inductive ArcTrace (a b : ℕ) : Type where
  | initial : ArcTrace a b
  | crossed (u v : ℕ) (hau : a < u) (hub : u < b) (hbv : b < v)
      (strip : CrossingStrip b u v) : ArcTrace a b

namespace ArcTrace

def edges {a b : ℕ} : ArcTrace a b → Finset (ℕ × ℕ)
  | .initial => ∅
  | .crossed _ _ _ _ _ strip => strip.edges

def triangles {a b : ℕ} : ArcTrace a b → Finset (ℕ × ℕ × ℕ)
  | .initial => ∅
  | .crossed u v _ _ _ strip => insert (a, u, v) strip.triangles

def startEdges {a b : ℕ} : ArcTrace a b → Finset (ℕ × ℕ)
  | .initial => {(a, b)}
  | .crossed u v _ _ _ _ => {(a, u), (a, v)}

end ArcTrace

namespace Triangulation

/-- Extract a chord starting at the root vertex. Unlike `crossingStrip`,
this does NOT count a root-incident edge as a crossed edge. -/
noncomputable def arcTrace {a v : ℕ} (T : Triangulation a v) (b : ℕ)
    (hab : a < b) (hbv : b ≤ v) : ArcTrace a b := by
  induction T with
  | edge a => exact .initial
  | @split a v w haw hwv left right ihl ihr =>
      if hbe : b = v then
        exact .initial
      else if hbw : b < w then
        exact ihl hab (by omega)
      else if hbw : b = w then
        exact .initial
      else
        have hwb : w < b := by omega
        have hbv' : b < v := by omega
        exact .crossed w v haw hwb hbv' (right.crossingStrip b hwb hbv')

theorem arcTrace_startEdges_subset {a v : ℕ} (T : Triangulation a v) (b : ℕ)
    (hab : a < b) (hbv : b ≤ v) :
    (T.arcTrace b hab hbv).startEdges ⊆ T.edges := by
  induction T with
  | edge a =>
      have hb : b = a + 1 := by omega
      subst b
      simp [arcTrace, ArcTrace.startEdges, edges]
  | @split a v w haw hwv left right ihl ihr =>
      by_cases hbe : b = v
      · subst b
        simp [arcTrace, ArcTrace.startEdges, edges]
      · by_cases hbw : b < w
        · intro e he
          simp only [arcTrace, dif_neg hbe, dif_pos hbw] at he
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihl hab (by omega) he))
        · by_cases hbw' : b = w
          · subst b
            simp only [arcTrace, dif_neg hbe, lt_self_iff_false, dite_false,
              dite_true, ArcTrace.startEdges, Finset.singleton_subset_iff]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ left.root_mem_edges)
          · simp only [arcTrace, dif_neg hbe, dif_neg hbw, dif_neg hbw',
              ArcTrace.startEdges, Finset.insert_subset_iff, Finset.singleton_subset_iff]
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ left.root_mem_edges),
              (Triangulation.split w haw hwv left right).root_mem_edges⟩

theorem arcTrace_edges_subset {a v : ℕ} (T : Triangulation a v) (b : ℕ)
    (hab : a < b) (hbv : b ≤ v) :
    (T.arcTrace b hab hbv).edges ⊆ T.edges := by
  induction T with
  | edge a => simp [arcTrace, ArcTrace.edges]
  | @split a v w haw hwv left right ihl ihr =>
      by_cases hbe : b = v
      · simp [arcTrace, hbe, ArcTrace.edges]
      · by_cases hbw : b < w
        · intro e he
          simp only [arcTrace, dif_neg hbe, dif_pos hbw] at he
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihl hab (by omega) he))
        · by_cases hbw' : b = w
          · simp [arcTrace, hbe, hbw, hbw', ArcTrace.edges]
          · intro e he
            simp only [arcTrace, dif_neg hbe, dif_neg hbw, dif_neg hbw', ArcTrace.edges] at he
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _
              (right.crossingStrip_edges_subset b (by omega) (by omega) he))

theorem arcTrace_triangles_subset {a v : ℕ} (T : Triangulation a v) (b : ℕ)
    (hab : a < b) (hbv : b ≤ v) :
    (T.arcTrace b hab hbv).triangles ⊆ T.triangles := by
  induction T with
  | edge a => simp [arcTrace, ArcTrace.triangles]
  | @split a v w haw hwv left right ihl ihr =>
      by_cases hbe : b = v
      · simp [arcTrace, hbe, ArcTrace.triangles]
      · by_cases hbw : b < w
        · intro e he
          simp only [arcTrace, dif_neg hbe, dif_pos hbw] at he
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (ihl hab (by omega) he))
        · by_cases hbw' : b = w
          · simp [arcTrace, hbe, hbw, hbw', ArcTrace.triangles]
          · intro e he
            simp only [arcTrace, dif_neg hbe, dif_neg hbw, dif_neg hbw',
              ArcTrace.triangles, Finset.mem_insert] at he
            rcases he with he | he
            · subst e
              simp [triangles]
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                (right.crossingStrip_triangles_subset b (by omega) (by omega) he))

/-- Exact geometric crossing criterion for the top-level chord `(a,b)`:
the trace neither skips crossed diagonals nor includes endpoint contacts. -/
theorem mem_arcTrace_edges {a v : ℕ} (T : Triangulation a v) (b : ℕ)
    (hab : a < b) (hbv : b ≤ v) (i j : ℕ) :
    (i, j) ∈ (T.arcTrace b hab hbv).edges ↔
      (i, j) ∈ T.edges ∧ a < i ∧ i < b ∧ b < j := by
  induction T with
  | edge a =>
      simp only [arcTrace, ArcTrace.edges, Finset.notMem_empty, false_iff]
      rintro ⟨hij, hai, hib, hbj⟩
      have := (Triangulation.edge a).mem_edges_bounds hij
      omega
  | @split a v w haw hwv left right ihl ihr =>
      by_cases hbe : b = v
      · simp only [arcTrace, dif_pos hbe, ArcTrace.edges, Finset.notMem_empty, false_iff]
        rintro ⟨hij, hai, hib, hbj⟩
        have := (Triangulation.split w haw hwv left right).mem_edges_bounds hij
        omega
      · by_cases hbw : b < w
        · simp only [arcTrace, dif_neg hbe, dif_pos hbw]
          change (i, j) ∈ (left.arcTrace b hab (by omega)).edges ↔ _
          rw [ihl hab (by omega)]
          simp only [edges, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro ⟨h, hai, hib, hbj⟩
            exact ⟨Or.inr (Or.inl h), hai, hib, hbj⟩
          · rintro ⟨h | h | h, hai, hib, hbj⟩
            · cases h
              omega
            · exact ⟨h, hai, hib, hbj⟩
            · have := right.mem_edges_bounds h
              omega
        · by_cases hbw' : b = w
          · simp only [arcTrace, dif_neg hbe, dif_neg hbw, dif_pos hbw',
              ArcTrace.edges, Finset.notMem_empty, false_iff]
            simp only [edges, Finset.mem_insert, Finset.mem_union]
            rintro ⟨h | h | h, hai, hib, hbj⟩
            · cases h
              omega
            · have := left.mem_edges_bounds h
              omega
            · have := right.mem_edges_bounds h
              omega
          · have hwb : w < b := by omega
            have hbv' : b < v := by omega
            simp only [arcTrace, dif_neg hbe, dif_neg hbw, dif_neg hbw', ArcTrace.edges]
            change (i, j) ∈ (right.crossingStrip b hwb hbv').edges ↔ _
            rw [right.mem_crossingStrip_edges]
            simp only [edges, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨h, hib, hbj⟩
              have := right.mem_edges_bounds h
              exact ⟨Or.inr (Or.inr h), by omega, hib, hbj⟩
            · rintro ⟨h | h | h, hai, hib, hbj⟩
              · cases h
                omega
              · have := left.mem_edges_bounds h
                omega
              · exact ⟨h, hib, hbj⟩

end Triangulation

/-- A single boundary-to-boundary lamination cuts out one interval of vertices.
We rotate the polygon so that its chosen starting vertex is `0`, outside
the cut; the one-colored interval then has endpoints `lo,hi` with `0<lo`.
The endpoints of the lamination itself lie in boundary EDGE interiors. -/
def cutColor (lo hi x : ℕ) : Bool := decide (lo ≤ x ∧ x ≤ hi)

@[simp] theorem cutColor_eq_true (lo hi x : ℕ) :
    cutColor lo hi x = true ↔ lo ≤ x ∧ x ≤ hi := by simp [cutColor]

@[simp] theorem cutColor_eq_false (lo hi x : ℕ) :
    cutColor lo hi x = false ↔ ¬ (lo ≤ x ∧ x ≤ hi) := by simp [cutColor]

theorem cutColor_zero {lo hi : ℕ} (hlo : 0 < lo) :
    cutColor lo hi 0 = false := by simp [cutColor]; omega

/-- All intermediate vertices between two vertices on the one-colored side
remain on that side. In particular a strip cannot leave a `11` edge. -/
theorem cutColor_convex {lo hi u w v : ℕ} (huw : u ≤ w) (hwv : w ≤ v)
    (hu : cutColor lo hi u = true) (hv : cutColor lo hi v = true) :
    cutColor lo hi w = true := by
  simp only [cutColor_eq_true] at *
  omega

/-- Mixed-color edges are a consecutive block along any nested chord strip.
This follows from interval geometry alone; no recurrence is assumed. -/
theorem cutColor_mixed_between {lo hi u₁ u₂ u₃ v₁ v₂ v₃ : ℕ}
    (hu12 : u₁ ≤ u₂) (hu23 : u₂ ≤ u₃) (hmid : u₃ < v₃)
    (hv32 : v₃ ≤ v₂) (hv21 : v₂ ≤ v₁)
    (h₁ : cutColor lo hi u₁ ≠ cutColor lo hi v₁)
    (h₃ : cutColor lo hi u₃ ≠ cutColor lo hi v₃) :
    cutColor lo hi u₂ ≠ cutColor lo hi v₂ := by
  unfold cutColor at *
  by_cases hu₁ : lo ≤ u₁ ∧ u₁ ≤ hi <;>
    by_cases hv₁ : lo ≤ v₁ ∧ v₁ ≤ hi <;>
    by_cases hu₂ : lo ≤ u₂ ∧ u₂ ≤ hi <;>
    by_cases hv₂ : lo ≤ v₂ ∧ v₂ ≤ hi <;>
    by_cases hu₃ : lo ≤ u₃ ∧ u₃ ≤ hi <;>
    by_cases hv₃ : lo ≤ v₃ ∧ v₃ ≤ hi <;>
    simp_all <;> omega

end KLL
