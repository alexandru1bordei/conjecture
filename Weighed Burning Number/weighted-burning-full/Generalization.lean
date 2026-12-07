import GraphStructure
import Distances

/-! Remark 8: arbitrary connected graphs on the centers preserve the obstruction. -/

namespace VertexWeightedBurning.Generalization

open Finset
open Formal

/-- Attach two paths of length two to every vertex of an arbitrary center graph. -/
def centerExtension {m : ℕ} (C : SimpleGraph (Fin m)) : SimpleGraph (Vertex m) where
  Adj x y := (x.1 = y.1 ∧ adj m x y) ∨
    (x.2 = .c ∧ y.2 = .c ∧ C.Adj x.1 y.1)
  symm := ⟨by
    intro x y h
    rcases h with ⟨hij, ha⟩ | ⟨hx, hy, ha⟩
    · exact Or.inl ⟨hij.symm, adj_symm ha⟩
    · exact Or.inr ⟨hy, hx, ha.symm⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨_, ha⟩ | ⟨_, _, ha⟩
    · exact adj_irrefl x ha
    · exact C.irrefl ha⟩

noncomputable instance {m : ℕ} (C : SimpleGraph (Fin m)) :
    DecidableRel (centerExtension C).Adj := Classical.decRel _

theorem center_adj {m : ℕ} (C : SimpleGraph (Fin m)) (i j : Fin m) :
    (centerExtension C).Adj (i, .c) (j, .c) ↔ C.Adj i j := by
  by_cases hij : i = j
  · subst j; simp [centerExtension, adj, adjB]
  · simp [centerExtension, hij]

theorem vertex_card {m : ℕ} (_C : SimpleGraph (Fin m)) :
    Fintype.card (Vertex m) = 5 * m := Structure.vertex_card m

/-- All edges incident to a noncenter are exactly the original local path edges. -/
theorem adj_noncenter {m : ℕ} (C : SimpleGraph (Fin m))
    (x y : Vertex m) (hy : y.2 ≠ .c) :
    (centerExtension C).Adj x y ↔ adj m x y := by
  rcases x with ⟨i, p⟩
  rcases y with ⟨j, q⟩
  by_cases hij : i = j
  · subst j
    cases p <;> cases q <;> simp_all [centerExtension, adj, adjB]
  · cases p <;> cases q <;> simp_all [centerExtension, adj, adjB]

theorem closed_noncenters_eq {m : ℕ} (C : SimpleGraph (Fin m)) (x : Vertex m) :
    insert x ((centerExtension C).neighborFinset x) ∩ Structure.noncenters m =
      Structure.closedNoncenterPair x := by
  rw [← Structure.closed_noncenters_eq]
  ext y
  simp only [mem_inter, mem_insert, SimpleGraph.mem_neighborFinset,
    Structure.mem_noncenters, Structure.T_adj]
  by_cases hy : y.2 = .c
  · simp [hy]
  · rw [adj_noncenter C x y hy]

theorem closed_noncenter_card {m : ℕ} (C : SimpleGraph (Fin m)) (x : Vertex m) :
    (insert x ((centerExtension C).neighborFinset x) ∩ Structure.noncenters m).card = 2 := by
  rw [closed_noncenters_eq, ← Structure.closed_noncenters_eq]
  exact Structure.closed_noncenter_card x

/-- The explicit finite positive uniformly weighted graph required by Remark 8. -/
abbrev weightedExtension {m : ℕ} (C : SimpleGraph (Fin m)) (w : ℕ)
    (hm : 0 < m) (hw : 0 < w) : FiniteWeightedGraph where
  V := Vertex m
  order := 5 * m
  order_pos := by omega
  encode := VertexWeightedBurning.toFin
  decode := VertexWeightedBurning.fromFin
  decode_encode := VertexWeightedBurning.fromFin_toFin
  encode_decode := VertexWeightedBurning.toFin_fromFin
  adj := (centerExtension C).Adj
  irrefl := fun _ => (centerExtension C).irrefl
  symm := fun h => h.symm
  weight := fun _ => w
  weight_pos := fun _ => hw
  maxWeight := w
  weight_le_max := fun _ => Nat.le_refl _
  max_attained := ⟨(⟨0, hm⟩, .c), rfl⟩

theorem asSimpleGraph_eq {m w : ℕ} (C : SimpleGraph (Fin m))
    (hm : 0 < m) (hw : 0 < w) :
    asSimpleGraph (weightedExtension C w hm hw) = centerExtension C := by
  ext x y
  rfl

theorem weight_uniform {m w : ℕ} (C : SimpleGraph (Fin m))
    (hm : 0 < m) (hw : 0 < w) (x : Vertex m) :
    (weightedExtension C w hm hw).weight x = w := rfl

def appendWalk {G : FiniteWeightedGraph} :
    {x y z : G.V} → GraphWalk G x y → GraphWalk G y z → GraphWalk G x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h p, q => .cons h (appendWalk p q)

def reverseWalk {G : FiniteWeightedGraph} :
    {x y : G.V} → GraphWalk G x y → GraphWalk G y x
  | _, _, .nil x => .nil x
  | _, _, .cons h p => appendWalk (reverseWalk p) (.cons (G.symm h) (.nil _))

def walkToCenter {m w : ℕ} (C : SimpleGraph (Fin m)) (hm : 0 < m) (hw : 0 < w)
    (x : Vertex m) : GraphWalk (weightedExtension C w hm hw) x (x.1, .c) :=
  match x with
  | (i, .v1) => .cons (y := (i, .u1)) (by left; simp [adj, adjB])
      (.cons (by left; simp [adj, adjB]) (.nil _))
  | (i, .u1) => .cons (by left; simp [adj, adjB]) (.nil _)
  | (i, .c) => .nil _
  | (i, .u2) => .cons (by left; simp [adj, adjB]) (.nil _)
  | (i, .v2) => .cons (y := (i, .u2)) (by left; simp [adj, adjB])
      (.cons (by left; simp [adj, adjB]) (.nil _))

def walkOnCenters {m w : ℕ} {C : SimpleGraph (Fin m)} {hm : 0 < m} {hw : 0 < w} :
    {i j : Fin m} → C.Walk i j →
      GraphWalk (weightedExtension C w hm hw) (i, .c) (j, .c)
  | _, _, .nil => .nil _
  | _, _, .cons h p => .cons (Or.inr ⟨rfl, rfl, h⟩) (walkOnCenters p)

theorem connected {m w : ℕ} (C : SimpleGraph (Fin m)) (hc : C.Connected)
    (hm : 0 < m) (hw : 0 < w) : Connected (weightedExtension C w hm hw) := by
  intro x y
  obtain ⟨p⟩ := hc x.1 y.1
  exact ⟨appendWalk (walkToCenter C hm hw x)
    (appendWalk (walkOnCenters p) (reverseWalk (walkToCenter C hm hw y)))⟩

theorem centerExtension_connected {m : ℕ} (C : SimpleGraph (Fin m)) (hc : C.Connected)
    (hm : 0 < m) : (centerExtension C).Connected := by
  have h := asSimpleGraph_connected (weightedExtension C 1 hm (by decide))
    (connected C hc hm (by decide))
  simpa only [asSimpleGraph_eq] using h

theorem walk_length_zero {G : FiniteWeightedGraph} {x y : G.V}
    (p : GraphWalk G x y) (h : p.length = 0) : x = y := by
  cases p with
  | nil => rfl
  | cons => simp [GraphWalk.length] at h

theorem walk_length_le_one {G : FiniteWeightedGraph} {x y : G.V}
    (p : GraphWalk G x y) (h : p.length ≤ 1) : x = y ∨ G.adj x y := by
  cases p with
  | nil => exact Or.inl rfl
  | cons ha p =>
    cases p with
    | nil => exact Or.inr ha
    | cons => simp [GraphWalk.length] at h

theorem short_walk_noncenter {m w : ℕ} (C : SimpleGraph (Fin m))
    {hm : 0 < m} {hw : 0 < w} {x y : Vertex m}
    (p : GraphWalk (weightedExtension C w hm hw) x y)
    (h : p.length ≤ 1) (hy : y.2 ≠ .c) : closedNbB x y = true := by
  rcases walk_length_le_one p h with hxy | ha
  · simp [closedNbB, hxy]
  · have ha' : adj m x y := (adj_noncenter C x y hy).mp ha
    by_cases hxy : x = y
    · simp [closedNbB, hxy]
    · simpa [closedNbB, hxy, adj] using ha'

/-- The counting functional only needs pointwise inequalities on noncenters. -/
theorem totalPrimeSum_le_on_noncenters {m : ℕ} {g h : Vertex m → ℕ}
    (hgh : ∀ y, y.2 ≠ .c → g y ≤ h y) : totalPrimeSum g ≤ totalPrimeSum h := by
  apply finSum_le_finSum
  intro i
  have h1 := hgh (i, .v1) (by simp)
  have h2 := hgh (i, .u1) (by simp)
  have h3 := hgh (i, .u2) (by simp)
  have h4 := hgh (i, .v2) (by simp)
  simp only [blockPrimeSum]
  omega

/-- The capacity obstruction remains valid for every choice of center edges. -/
theorem not_coversIn_two_w {m w : ℕ} (C : SimpleGraph (Fin m))
    (hm : 0 < m) (hw : 0 < w) (h : 3 * w < 4 * m) :
    ¬ CoversIn (weightedExtension C w hm hw) (2 * w) := by
  rintro ⟨sources, hcov⟩
  let S : Fin w → Vertex m := fun j => sources ⟨j.val, by omega⟩
  let R : Fin w → Vertex m := fun j => sources ⟨w + j.val, by omega⟩
  let covS : Vertex m → Nat := fun y => b2n (anyFin (fun j : Fin w => closedNbB (S j) y))
  let covR : Vertex m → Nat := fun y => b2n (anyFin (fun j : Fin w => eqB (R j) y))
  have hpt : ∀ y : Vertex m, y.2 ≠ .c → 1 ≤ covS y + covR y := by
    intro y hy
    rcases hcov y with ⟨⟨t, ht⟩, p, hp⟩
    rw [GraphWalk.weight_uniform w (by intro; rfl)] at hp
    rw [Nat.mul_comm w] at hp
    change p.length * w ≤ 2 * w - 1 - t at hp
    by_cases hlt : t < w
    · have hlen : p.length ≤ 1 := by
        by_cases h2 : 2 ≤ p.length
        · have hmul : 2 * w ≤ p.length * w := Nat.mul_le_mul_right w h2
          omega
        · omega
      have hnb : closedNbB (S ⟨t, hlt⟩) y = true := short_walk_noncenter C p hlen hy
      have hany : anyFin (fun j : Fin w => closedNbB (S j) y) = true :=
        anyFin_eq_true.mpr ⟨⟨t, hlt⟩, hnb⟩
      have h1 : covS y = 1 := by dsimp only [covS]; rw [hany]; rfl
      omega
    · have hlen : p.length = 0 := by
        by_cases h1 : 1 ≤ p.length
        · have hmul : 1 * w ≤ p.length * w := Nat.mul_le_mul_right w h1
          omega
        · omega
      have heq : sources ⟨t, ht⟩ = y := walk_length_zero p hlen
      have hidx : (⟨w + (t - w), by omega⟩ : Fin (2 * w)) = ⟨t, ht⟩ := by
        apply Fin.ext; dsimp; omega
      have hreq : eqB (R ⟨t - w, by omega⟩) y = true := by
        dsimp only [R]
        rw [hidx, heq]
        simp [eqB]
      have hany : anyFin (fun j : Fin w => eqB (R j) y) = true :=
        anyFin_eq_true.mpr ⟨⟨t - w, by omega⟩, hreq⟩
      have h1 : covR y = 1 := by dsimp only [covR]; rw [hany]; rfl
      omega
  have hlower : 4 * m ≤ totalPrimeSum covS + totalPrimeSum covR := by
    have h1 : totalPrimeSum (fun _ : Vertex m => 1) = 4 * m := by
      simp only [totalPrimeSum, blockPrimeSum, finSum_const]
      omega
    have h2 : totalPrimeSum (fun _ : Vertex m => 1) ≤ totalPrimeSum (fun y => covS y + covR y) :=
      totalPrimeSum_le_on_noncenters hpt
    have h3 : totalPrimeSum (fun y => covS y + covR y) = totalPrimeSum covS + totalPrimeSum covR :=
      totalPrimeSum_add covS covR
    omega
  have hS : totalPrimeSum covS ≤ 2 * w := by
    have h1 : totalPrimeSum covS ≤
        totalPrimeSum (fun y => finSum (fun j : Fin w => b2n (closedNbB (S j) y))) :=
      totalPrimeSum_le (fun y => b2n_anyFin_le_finSum (fun j => closedNbB (S j) y))
    have h2 : totalPrimeSum (fun y => finSum (fun j : Fin w => b2n (closedNbB (S j) y))) =
        finSum (fun j : Fin w => totalPrimeSum (fun y => b2n (closedNbB (S j) y))) :=
      totalPrimeSum_finSum (fun j y => b2n (closedNbB (S j) y))
    have h3 : finSum (fun j : Fin w => totalPrimeSum (fun y => b2n (closedNbB (S j) y))) = w * 2 := by
      have hf : (fun j : Fin w => totalPrimeSum (fun y => b2n (closedNbB (S j) y))) =
                (fun _ : Fin w => 2) := funext (fun j => totalPrimeSum_closedNb (S j))
      rw [hf, finSum_const]
    omega
  have hR : totalPrimeSum covR ≤ w := by
    have h1 : totalPrimeSum covR ≤
        totalPrimeSum (fun y => finSum (fun j : Fin w => b2n (eqB (R j) y))) :=
      totalPrimeSum_le (fun y => b2n_anyFin_le_finSum (fun j => eqB (R j) y))
    have h2 : totalPrimeSum (fun y => finSum (fun j : Fin w => b2n (eqB (R j) y))) =
        finSum (fun j : Fin w => totalPrimeSum (fun y => b2n (eqB (R j) y))) :=
      totalPrimeSum_finSum (fun j y => b2n (eqB (R j) y))
    have h3 : finSum (fun j : Fin w => totalPrimeSum (fun y => b2n (eqB (R j) y))) ≤
        finSum (fun _ : Fin w => 1) :=
      finSum_le_finSum _ _ (fun j => totalPrimeSum_eq_le (R j))
    rw [finSum_const] at h3
    omega
  omega

/-- Remark 8's lower bound is for the actual least covering-burning time. -/
theorem burning_lower_bound {m w : ℕ} (C : SimpleGraph (Fin m))
    (hm : 0 < m) (hw : 0 < w) (h : 3 * w < 4 * m) :
    2 * w + 1 ≤ burningNumber (weightedExtension C w hm hw) := by
  by_contra hn
  have hb : burningNumber (weightedExtension C w hm hw) ≤ 2 * w := by omega
  exact not_coversIn_two_w C hm hw h ((burningNumber_le_iff _ _).mp hb)

theorem not_coversIn_below {m w B : ℕ} (C : SimpleGraph (Fin m))
    (hm : 0 < m) (hw : 0 < w) (h : 3 * w < 4 * m) (hB : B ≤ 2 * w) :
    ¬ CoversIn (weightedExtension C w hm hw) B :=
  fun hcover => not_coversIn_two_w C hm hw h (coversIn_mono _ hB hcover)

/-- Full constructive statement of the final remark: the center graph is arbitrary,
and connectivity is its only graph-theoretic hypothesis. -/
theorem remark8 {m w : ℕ} (C : SimpleGraph (Fin m)) (hc : C.Connected)
    (hm : 0 < m) (hw : 0 < w) (h : 3 * w < 4 * m) :
    let G := weightedExtension C w hm hw
    Connected G ∧ G.order = 5 * m ∧ G.maxWeight = w ∧
      (∀ x : Vertex m,
        (insert x ((centerExtension C).neighborFinset x) ∩ Structure.noncenters m).card = 2) ∧
      2 * w + 1 ≤ burningNumber G := by
  exact ⟨connected C hc hm hw, rfl, rfl, closed_noncenter_card C,
    burning_lower_bound C hm hw h⟩

theorem remark8_exists {m w : ℕ} (C : SimpleGraph (Fin m)) (hc : C.Connected)
    (hm : 0 < m) (hw : 0 < w) (h : 3 * w < 4 * m) :
    ∃ G : FiniteWeightedGraph, Connected G ∧ G.order = 5 * m ∧ G.maxWeight = w ∧
      2 * w + 1 ≤ burningNumber G := by
  exact ⟨weightedExtension C w hm hw, connected C hc hm hw, rfl, rfl,
    burning_lower_bound C hm hw h⟩

/-- The clique explicitly named in Remark 8. -/
theorem clique_center_example {m w : ℕ} (hm : 0 < m) (hw : 0 < w)
    (h : 3 * w < 4 * m) :
    Connected (weightedExtension (⊤ : SimpleGraph (Fin m)) w hm hw) ∧
      2 * w + 1 ≤ burningNumber (weightedExtension (⊤ : SimpleGraph (Fin m)) w hm hw) := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact ⟨connected _ SimpleGraph.connected_top hm hw, burning_lower_bound _ hm hw h⟩

/-- The star explicitly named in Remark 8, centered at the first center. -/
theorem star_center_example {m w : ℕ} (hm : 0 < m) (hw : 0 < w)
    (h : 3 * w < 4 * m) :
    let C := SimpleGraph.starGraph (⟨0, hm⟩ : Fin m)
    Connected (weightedExtension C w hm hw) ∧
      2 * w + 1 ≤ burningNumber (weightedExtension C w hm hw) := by
  exact ⟨connected _ (SimpleGraph.connected_starGraph _) hm hw,
    burning_lower_bound _ hm hw h⟩

#print axioms remark8
#print axioms remark8_exists
#print axioms clique_center_example
#print axioms star_center_example

end VertexWeightedBurning.Generalization
