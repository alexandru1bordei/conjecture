import FormalConsequences

/-! The first counterexample within the positive uniform T_m family.
Each exceptional small parameter pair is certified by actual walks. -/
namespace VertexWeightedBurning.Formal
namespace MinimalityCertificate

private def localWalk {m : Nat} (i : Fin m) :
    (p q : LocalPos) → Walk m (i, p) (i, q)
  | .v1, .v1 => .nil _
  | .v1, .u1 => .cons (y := (i, .u1)) (by simp [adj, adjB]) (.nil _)
  | .v1, .c => .cons (y := (i, .u1)) (by simp [adj, adjB]) (.cons (y := (i, .c)) (by simp [adj, adjB]) (.nil _))
  | .v1, .u2 => .cons (y := (i, .u1)) (by simp [adj, adjB]) (.cons (y := (i, .c)) (by simp [adj, adjB]) (.cons (y := (i, .u2)) (by simp [adj, adjB]) (.nil _)))
  | .v1, .v2 => .cons (y := (i, .u1)) (by simp [adj, adjB]) (.cons (y := (i, .c)) (by simp [adj, adjB]) (.cons (y := (i, .u2)) (by simp [adj, adjB]) (.cons (y := (i, .v2)) (by simp [adj, adjB]) (.nil _))))
  | .u1, .v1 => .cons (y := (i, .v1)) (by simp [adj, adjB]) (.nil _)
  | .u1, .u1 => .nil _
  | .u1, .c => .cons (y := (i, .c)) (by simp [adj, adjB]) (.nil _)
  | .u1, .u2 => .cons (y := (i, .c)) (by simp [adj, adjB]) (.cons (y := (i, .u2)) (by simp [adj, adjB]) (.nil _))
  | .u1, .v2 => .cons (y := (i, .c)) (by simp [adj, adjB]) (.cons (y := (i, .u2)) (by simp [adj, adjB]) (.cons (y := (i, .v2)) (by simp [adj, adjB]) (.nil _)))
  | .c, .v1 => .cons (y := (i, .u1)) (by simp [adj, adjB]) (.cons (y := (i, .v1)) (by simp [adj, adjB]) (.nil _))
  | .c, .u1 => .cons (y := (i, .u1)) (by simp [adj, adjB]) (.nil _)
  | .c, .c => .nil _
  | .c, .u2 => .cons (y := (i, .u2)) (by simp [adj, adjB]) (.nil _)
  | .c, .v2 => .cons (y := (i, .u2)) (by simp [adj, adjB]) (.cons (y := (i, .v2)) (by simp [adj, adjB]) (.nil _))
  | .u2, .v1 => .cons (y := (i, .c)) (by simp [adj, adjB]) (.cons (y := (i, .u1)) (by simp [adj, adjB]) (.cons (y := (i, .v1)) (by simp [adj, adjB]) (.nil _)))
  | .u2, .u1 => .cons (y := (i, .c)) (by simp [adj, adjB]) (.cons (y := (i, .u1)) (by simp [adj, adjB]) (.nil _))
  | .u2, .c => .cons (y := (i, .c)) (by simp [adj, adjB]) (.nil _)
  | .u2, .u2 => .nil _
  | .u2, .v2 => .cons (y := (i, .v2)) (by simp [adj, adjB]) (.nil _)
  | .v2, .v1 => .cons (y := (i, .u2)) (by simp [adj, adjB]) (.cons (y := (i, .c)) (by simp [adj, adjB]) (.cons (y := (i, .u1)) (by simp [adj, adjB]) (.cons (y := (i, .v1)) (by simp [adj, adjB]) (.nil _))))
  | .v2, .u1 => .cons (y := (i, .u2)) (by simp [adj, adjB]) (.cons (y := (i, .c)) (by simp [adj, adjB]) (.cons (y := (i, .u1)) (by simp [adj, adjB]) (.nil _)))
  | .v2, .c => .cons (y := (i, .u2)) (by simp [adj, adjB]) (.cons (y := (i, .c)) (by simp [adj, adjB]) (.nil _))
  | .v2, .u2 => .cons (y := (i, .u2)) (by simp [adj, adjB]) (.nil _)
  | .v2, .v2 => .nil _

private def centerDown {m : Nat} (j : Fin m) :
    (d : Nat) → (h : j.val + d < m) →
      Walk m (⟨j.val + d, h⟩, .c) (j, .c)
  | 0, _ => .nil _
  | d + 1, h => .cons (adj_center_pred (j.val + d) h)
      (centerDown j d (by omega))

private def centerWalk {m : Nat} (i j : Fin m) : Walk m (i, .c) (j, .c) := by
  by_cases h : j.val ≤ i.val
  · have hb : j.val + (i.val - j.val) < m := by omega
    simpa only [Nat.add_sub_of_le h] using centerDown j (i.val - j.val) hb
  · have hij : i.val ≤ j.val := by omega
    have hb : i.val + (j.val - i.val) < m := by omega
    have hp : Walk m (j, .c) (i, .c) := by
      simpa only [Nat.add_sub_of_le hij] using centerDown i (j.val - i.val) hb
    exact hp.reverse

/-- A terminating computable walk, used solely to verify the certificates. -/
private def canonicalWalk {m : Nat} (x y : Vertex m) : Walk m x y := by
  rcases x with ⟨i, p⟩
  rcases y with ⟨j, q⟩
  by_cases h : i = j
  · subst j
    exact localWalk i p q
  · exact (walkToCenter (i, p)).append
      ((centerWalk i j).append (walkToCenter (j, q)).reverse)

/-- Every finite certificate checks the weight of an actual graph walk. -/
private def Valid {m : Nat} (w B : Nat) (sources : Fin B → Fin (5 * m)) : Prop :=
  ∀ y : Fin (5 * m), ∃ t : Fin B,
    (canonicalWalk (fromFin (sources t)) (fromFin y)).weight (fun _ => w) ≤ B - 1 - t.val

private instance {m w B : Nat} (sources : Fin B → Fin (5 * m)) :
    Decidable (Valid (m := m) w B sources) :=
  inferInstanceAs (Decidable (∀ y : Fin (5 * m), ∃ t : Fin B,
    (canonicalWalk (fromFin (sources t)) (fromFin y)).weight (fun _ => w) ≤ B - 1 - t.val))

private theorem valid_covers {m w B : Nat} (hm : 0 < m) (hw : 0 < w)
    (sources : Fin B → Fin (5 * m)) (h : Valid (m := m) w B sources) :
    CoversIn (treeGraph m w hm hw) B := by
  apply (treeGraph_covers_iff m w B hm hw).mpr
  refine ⟨fun t => fromFin (sources t), ?_⟩
  intro y
  obtain ⟨t, ht⟩ := h (toFin y)
  rw [fromFin_toFin] at ht
  exact ⟨t, canonicalWalk _ _, ht⟩

private theorem cover_1_1 : CoversIn (treeGraph 1 1 (by decide) (by decide)) 3 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 3 => match t.val with
    | 0 => (2 : Fin 5)
    | _ => 0) (by decide)

private theorem cover_1_2 : CoversIn (treeGraph 1 2 (by decide) (by decide)) 4 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 4 => match t.val with
    | 0 => (1 : Fin 5)
    | 2 => (3 : Fin 5)
    | 3 => (4 : Fin 5)
    | _ => 0) (by decide)

private theorem cover_1_3 : CoversIn (treeGraph 1 3 (by decide) (by decide)) 4 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 4 => match t.val with
    | 0 => (1 : Fin 5)
    | 1 => (3 : Fin 5)
    | 2 => (4 : Fin 5)
    | _ => 0) (by decide)

private theorem cover_2_1 : CoversIn (treeGraph 2 1 (by decide) (by decide)) 4 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 4 => match t.val with
    | 0 => (2 : Fin 10)
    | _ => 0) (by decide)

private theorem cover_2_2 : CoversIn (treeGraph 2 2 (by decide) (by decide)) 5 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 5 => match t.val with
    | 0 => (7 : Fin 10)
    | 4 => (4 : Fin 10)
    | _ => 0) (by decide)

private theorem cover_2_3 : CoversIn (treeGraph 2 3 (by decide) (by decide)) 6 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 6 => match t.val with
    | 0 => (7 : Fin 10)
    | 1 => (2 : Fin 10)
    | 2 => (6 : Fin 10)
    | 4 => (4 : Fin 10)
    | 5 => (9 : Fin 10)
    | _ => 0) (by decide)

private theorem cover_2_4 : CoversIn (treeGraph 2 4 (by decide) (by decide)) 7 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 7 => match t.val with
    | 0 => (7 : Fin 10)
    | 1 => (2 : Fin 10)
    | 4 => (4 : Fin 10)
    | 5 => (5 : Fin 10)
    | 6 => (9 : Fin 10)
    | _ => 0) (by decide)

private theorem cover_2_5 : CoversIn (treeGraph 2 5 (by decide) (by decide)) 8 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 8 => match t.val with
    | 0 => (7 : Fin 10)
    | 1 => (2 : Fin 10)
    | 4 => (4 : Fin 10)
    | 5 => (5 : Fin 10)
    | 6 => (9 : Fin 10)
    | _ => 0) (by decide)

private theorem cover_2_6 : CoversIn (treeGraph 2 6 (by decide) (by decide)) 8 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 8 => match t.val with
    | 0 => (7 : Fin 10)
    | 3 => (1 : Fin 10)
    | 4 => (3 : Fin 10)
    | 5 => (4 : Fin 10)
    | 6 => (5 : Fin 10)
    | 7 => (9 : Fin 10)
    | _ => 0) (by decide)

private theorem cover_2_7 : CoversIn (treeGraph 2 7 (by decide) (by decide)) 9 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 9 => match t.val with
    | 0 => (7 : Fin 10)
    | 3 => (1 : Fin 10)
    | 4 => (3 : Fin 10)
    | 5 => (4 : Fin 10)
    | 6 => (5 : Fin 10)
    | 7 => (9 : Fin 10)
    | _ => 0) (by decide)

private theorem cover_2_8 : CoversIn (treeGraph 2 8 (by decide) (by decide)) 9 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 9 => match t.val with
    | 0 => (7 : Fin 10)
    | 2 => (1 : Fin 10)
    | 3 => (3 : Fin 10)
    | 4 => (4 : Fin 10)
    | 5 => (5 : Fin 10)
    | 6 => (9 : Fin 10)
    | _ => 0) (by decide)

private theorem cover_3_1 : CoversIn (treeGraph 3 1 (by decide) (by decide)) 4 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 4 => match t.val with
    | 0 => (7 : Fin 15)
    | _ => 0) (by decide)

private theorem cover_3_2 : CoversIn (treeGraph 3 2 (by decide) (by decide)) 6 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 6 => match t.val with
    | 0 => (7 : Fin 15)
    | 1 => (12 : Fin 15)
    | 5 => (4 : Fin 15)
    | _ => 0) (by decide)

private theorem cover_3_3 : CoversIn (treeGraph 3 3 (by decide) (by decide)) 7 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 7 => match t.val with
    | 0 => (7 : Fin 15)
    | 1 => (1 : Fin 15)
    | 4 => (4 : Fin 15)
    | 5 => (10 : Fin 15)
    | 6 => (14 : Fin 15)
    | _ => 0) (by decide)

private theorem cover_3_4 : CoversIn (treeGraph 3 4 (by decide) (by decide)) 8 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 8 => match t.val with
    | 0 => (7 : Fin 15)
    | 1 => (12 : Fin 15)
    | 2 => (1 : Fin 15)
    | 3 => (3 : Fin 15)
    | 4 => (5 : Fin 15)
    | 5 => (9 : Fin 15)
    | 6 => (10 : Fin 15)
    | 7 => (14 : Fin 15)
    | _ => 0) (by decide)

private theorem cover_3_5 : CoversIn (treeGraph 3 5 (by decide) (by decide)) 9 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 9 => match t.val with
    | 0 => (7 : Fin 15)
    | 1 => (12 : Fin 15)
    | 2 => (2 : Fin 15)
    | 3 => (6 : Fin 15)
    | 5 => (4 : Fin 15)
    | 6 => (9 : Fin 15)
    | 7 => (10 : Fin 15)
    | 8 => (14 : Fin 15)
    | _ => 0) (by decide)

private theorem cover_3_6 : CoversIn (treeGraph 3 6 (by decide) (by decide)) 10 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 10 => match t.val with
    | 0 => (7 : Fin 15)
    | 1 => (12 : Fin 15)
    | 2 => (2 : Fin 15)
    | 5 => (4 : Fin 15)
    | 6 => (5 : Fin 15)
    | 7 => (9 : Fin 15)
    | 8 => (10 : Fin 15)
    | 9 => (14 : Fin 15)
    | _ => 0) (by decide)

private theorem cover_3_7 : CoversIn (treeGraph 3 7 (by decide) (by decide)) 11 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 11 => match t.val with
    | 0 => (7 : Fin 15)
    | 1 => (12 : Fin 15)
    | 2 => (2 : Fin 15)
    | 5 => (4 : Fin 15)
    | 6 => (5 : Fin 15)
    | 7 => (9 : Fin 15)
    | 8 => (10 : Fin 15)
    | 9 => (14 : Fin 15)
    | _ => 0) (by decide)

private theorem cover_3_8 : CoversIn (treeGraph 3 8 (by decide) (by decide)) 11 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 11 => match t.val with
    | 0 => (7 : Fin 15)
    | 1 => (12 : Fin 15)
    | 4 => (1 : Fin 15)
    | 5 => (3 : Fin 15)
    | 6 => (4 : Fin 15)
    | 7 => (5 : Fin 15)
    | 8 => (9 : Fin 15)
    | 9 => (10 : Fin 15)
    | 10 => (14 : Fin 15)
    | _ => 0) (by decide)

private theorem cover_3_9 : CoversIn (treeGraph 3 9 (by decide) (by decide)) 12 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 12 => match t.val with
    | 0 => (7 : Fin 15)
    | 1 => (12 : Fin 15)
    | 4 => (1 : Fin 15)
    | 5 => (3 : Fin 15)
    | 6 => (4 : Fin 15)
    | 7 => (5 : Fin 15)
    | 8 => (9 : Fin 15)
    | 9 => (10 : Fin 15)
    | 10 => (14 : Fin 15)
    | _ => 0) (by decide)

private theorem cover_3_10 : CoversIn (treeGraph 3 10 (by decide) (by decide)) 13 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 13 => match t.val with
    | 0 => (7 : Fin 15)
    | 4 => (1 : Fin 15)
    | 5 => (3 : Fin 15)
    | 6 => (4 : Fin 15)
    | 7 => (5 : Fin 15)
    | 8 => (9 : Fin 15)
    | 9 => (10 : Fin 15)
    | 10 => (11 : Fin 15)
    | 11 => (13 : Fin 15)
    | 12 => (14 : Fin 15)
    | _ => 0) (by decide)

private theorem cover_3_11 : CoversIn (treeGraph 3 11 (by decide) (by decide)) 13 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 13 => match t.val with
    | 0 => (7 : Fin 15)
    | 3 => (1 : Fin 15)
    | 4 => (3 : Fin 15)
    | 5 => (4 : Fin 15)
    | 6 => (5 : Fin 15)
    | 7 => (9 : Fin 15)
    | 8 => (10 : Fin 15)
    | 9 => (11 : Fin 15)
    | 10 => (13 : Fin 15)
    | 11 => (14 : Fin 15)
    | _ => 0) (by decide)

private theorem cover_3_12 : CoversIn (treeGraph 3 12 (by decide) (by decide)) 14 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 14 => match t.val with
    | 0 => (7 : Fin 15)
    | 3 => (1 : Fin 15)
    | 4 => (3 : Fin 15)
    | 5 => (4 : Fin 15)
    | 6 => (5 : Fin 15)
    | 7 => (9 : Fin 15)
    | 8 => (10 : Fin 15)
    | 9 => (11 : Fin 15)
    | 10 => (13 : Fin 15)
    | 11 => (14 : Fin 15)
    | _ => 0) (by decide)

private theorem cover_3_13 : CoversIn (treeGraph 3 13 (by decide) (by decide)) 14 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 14 => match t.val with
    | 0 => (7 : Fin 15)
    | 2 => (1 : Fin 15)
    | 3 => (3 : Fin 15)
    | 4 => (4 : Fin 15)
    | 5 => (5 : Fin 15)
    | 6 => (9 : Fin 15)
    | 7 => (10 : Fin 15)
    | 8 => (11 : Fin 15)
    | 9 => (13 : Fin 15)
    | 10 => (14 : Fin 15)
    | _ => 0) (by decide)

private theorem cover_4_1 : CoversIn (treeGraph 4 1 (by decide) (by decide)) 5 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 5 => match t.val with
    | 0 => (7 : Fin 20)
    | _ => 0) (by decide)

private theorem cover_4_2 : CoversIn (treeGraph 4 2 (by decide) (by decide)) 7 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 7 => match t.val with
    | 0 => (7 : Fin 20)
    | 1 => (17 : Fin 20)
    | _ => 0) (by decide)

private theorem cover_4_3 : CoversIn (treeGraph 4 3 (by decide) (by decide)) 8 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 8 => match t.val with
    | 0 => (7 : Fin 20)
    | 1 => (12 : Fin 20)
    | 3 => (3 : Fin 20)
    | 4 => (15 : Fin 20)
    | 5 => (19 : Fin 20)
    | _ => 0) (by decide)

private theorem cover_4_4 : CoversIn (treeGraph 4 4 (by decide) (by decide)) 9 := by
  exact valid_covers (by decide) (by decide)
    (fun t : Fin 9 => match t.val with
    | 0 => (7 : Fin 20)
    | 1 => (15 : Fin 20)
    | 2 => (18 : Fin 20)
    | 4 => (3 : Fin 20)
    | 5 => (10 : Fin 20)
    | 6 => (14 : Fin 20)
    | _ => 0) (by decide)


/-- Once the weight is at least the order minus one, activating every vertex
fits under the conjectured square-root bound. -/
private theorem order_le_ceilSqrt_mul {n w : Nat} (hn : 1 < n) (hw : n - 1 ≤ w) :
    n ≤ ceilSqrt (n * w) := by
  by_cases hgood : n ≤ ceilSqrt (n * w)
  · exact hgood
  exfalso
  have hb : ceilSqrt (n * w) ≤ n - 1 := by omega
  have hs := le_ceilSqrt_square (n * w)
  have hsq := Nat.mul_le_mul hb hb
  have hstrict : (n - 1) * (n - 1) < n * (n - 1) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hweight := Nat.mul_le_mul_left n hw
  omega

private theorem large_weight_covers (m w : Nat) (hm : 0 < m) (hw : 0 < w)
    (hlarge : 5 * m - 1 ≤ w) :
    burningNumber (treeGraph m w hm hw) ≤ ceilSqrt (5 * m * w) := by
  have hbound : burningNumber (treeGraph m w hm hw) ≤ 5 * m :=
    (burningNumber_le_iff _ _).mpr (coversIn_order _)
  exact Nat.le_trans hbound (order_le_ceilSqrt_mul (by omega) hlarge)

private theorem ceilSqrt_eq_of_bounds (n b : Nat)
    (hlower : (b - 1) * (b - 1) < n) (hupper : n ≤ b * b) :
    ceilSqrt n = b := by
  apply Nat.le_antisymm ((ceilSqrt_le_iff n b).mpr hupper)
  by_cases hgood : b ≤ ceilSqrt n
  · exact hgood
  exfalso
  have hb : ceilSqrt n ≤ b - 1 := by omega
  have hsq := Nat.mul_le_mul hb hb
  have hn := le_ceilSqrt_square n
  omega

private theorem small_1 (w : Nat) (hw : 0 < w) (hsmall : w < 4) :
    burningNumber (treeGraph 1 w (by decide) hw) ≤ ceilSqrt (5 * w) := by
  have hcases : w = 1 ∨ w = 2 ∨ w = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · have hB : ceilSqrt (5 * 1) = 3 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_1_1
  · have hB : ceilSqrt (5 * 2) = 4 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_1_2
  · have hB : ceilSqrt (5 * 3) = 4 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_1_3

private theorem small_2 (w : Nat) (hw : 0 < w) (hsmall : w < 9) :
    burningNumber (treeGraph 2 w (by decide) hw) ≤ ceilSqrt (10 * w) := by
  have hcases : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hB : ceilSqrt (10 * 1) = 4 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_2_1
  · have hB : ceilSqrt (10 * 2) = 5 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_2_2
  · have hB : ceilSqrt (10 * 3) = 6 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_2_3
  · have hB : ceilSqrt (10 * 4) = 7 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_2_4
  · have hB : ceilSqrt (10 * 5) = 8 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_2_5
  · have hB : ceilSqrt (10 * 6) = 8 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_2_6
  · have hB : ceilSqrt (10 * 7) = 9 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_2_7
  · have hB : ceilSqrt (10 * 8) = 9 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_2_8

private theorem small_3 (w : Nat) (hw : 0 < w) (hsmall : w < 14) :
    burningNumber (treeGraph 3 w (by decide) hw) ≤ ceilSqrt (15 * w) := by
  have hcases : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hB : ceilSqrt (15 * 1) = 4 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_3_1
  · have hB : ceilSqrt (15 * 2) = 6 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_3_2
  · have hB : ceilSqrt (15 * 3) = 7 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_3_3
  · have hB : ceilSqrt (15 * 4) = 8 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_3_4
  · have hB : ceilSqrt (15 * 5) = 9 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_3_5
  · have hB : ceilSqrt (15 * 6) = 10 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_3_6
  · have hB : ceilSqrt (15 * 7) = 11 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_3_7
  · have hB : ceilSqrt (15 * 8) = 11 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_3_8
  · have hB : ceilSqrt (15 * 9) = 12 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_3_9
  · have hB : ceilSqrt (15 * 10) = 13 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_3_10
  · have hB : ceilSqrt (15 * 11) = 13 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_3_11
  · have hB : ceilSqrt (15 * 12) = 14 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_3_12
  · have hB : ceilSqrt (15 * 13) = 14 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr cover_3_13

end MinimalityCertificate

/-- No positive uniform T_m with fewer than twenty vertices violates the
conjectured bound, for any positive integral uniform weight. -/
theorem small_family_satisfies_conjecture (m w : Nat) (hm : 0 < m) (hw : 0 < w)
    (hsmall : m < 4) :
    burningNumber (treeGraph m w hm hw) ≤ ceilSqrt (5 * m * w) := by
  by_cases hlarge : 5 * m - 1 ≤ w
  · exact MinimalityCertificate.large_weight_covers m w hm hw hlarge
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact MinimalityCertificate.small_1 w hw (by omega)
  · exact MinimalityCertificate.small_2 w hw (by omega)
  · exact MinimalityCertificate.small_3 w hw (by omega)

/-- At order twenty, all smaller positive uniform weights satisfy the bound. -/
theorem t4_weights_below_five_satisfy_conjecture (w : Nat) (hw : 0 < w)
    (hsmall : w < 5) :
    burningNumber (treeGraph 4 w (by decide) hw) ≤ ceilSqrt (20 * w) := by
  have hcases : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · have hB : ceilSqrt (20 * 1) = 5 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr MinimalityCertificate.cover_4_1
  · have hB : ceilSqrt (20 * 2) = 7 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr MinimalityCertificate.cover_4_2
  · have hB : ceilSqrt (20 * 3) = 8 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr MinimalityCertificate.cover_4_3
  · have hB : ceilSqrt (20 * 4) = 9 := MinimalityCertificate.ceilSqrt_eq_of_bounds _ _ (by decide) (by decide)
    rw [hB]
    exact (burningNumber_le_iff _ _).mpr MinimalityCertificate.cover_4_4

/-- The twenty-vertex, weight-five example is lexicographically first in this
family: first by order, and then by positive uniform weight. -/
theorem t4_minimal_within_uniform_family (m w : Nat) (hm : 0 < m) (hw : 0 < w)
    (hearlier : m < 4 ∨ m = 4 ∧ w < 5) :
    burningNumber (treeGraph m w hm hw) ≤ ceilSqrt (5 * m * w) := by
  rcases hearlier with hm4 | ⟨rfl, hw5⟩
  · exact small_family_satisfies_conjecture m w hm hw hm4
  · exact t4_weights_below_five_satisfy_conjecture w hw hw5

/-- Any counterexample in the uniform family has at least four blocks. -/
theorem uniform_counterexample_requires_four_blocks (m w : Nat) (hm : 0 < m)
    (hw : 0 < w)
    (hfail : ceilSqrt (5 * m * w) < burningNumber (treeGraph m w hm hw)) :
    4 ≤ m := by
  by_cases hfour : 4 ≤ m
  · exact hfour
  have hbound := small_family_satisfies_conjecture m w hm hw (by omega)
  omega

/-- For the four-block tree, a violating positive uniform weight is at least five. -/
theorem t4_counterexample_requires_weight_five (w : Nat) (hw : 0 < w)
    (hfail : ceilSqrt (20 * w) < burningNumber (treeGraph 4 w (by decide) hw)) :
    5 ≤ w := by
  by_cases hfive : 5 ≤ w
  · exact hfive
  have hbound := t4_weights_below_five_satisfy_conjecture w hw (by omega)
  omega

#print axioms small_family_satisfies_conjecture
#print axioms t4_weights_below_five_satisfy_conjecture
#print axioms t4_minimal_within_uniform_family

end VertexWeightedBurning.Formal
