/-
  Counterexample.lean
  Repaired self-contained Lean 4 proof (zero external packages) supporting
  the refutation of Conjecture 3.3 of Masinan, Ataiy, Mehrabiun, and Rahmani,
  "Vertex-Weighted Graph Burning: Bounds and Algorithms" (arXiv:2612.02839v1).

  Run with:
    lean Counterexample.lean
  See FormalConsequences.lean for the universal conjecture refutation,
  ceiling-square-root and minimum-burning-number conclusions.
  See DynamicSemantics.lean for the legal activation process equivalence.
-/

namespace VertexWeightedBurning

/-! ## 1. Finite Sums and Boolean Union Bound -/

def b2n (b : Bool) : Nat := if b then 1 else 0

theorem b2n_or_le (a b : Bool) : b2n (a || b) ≤ b2n a + b2n b := by
  cases a <;> cases b <;> decide

def anyFin : {k : Nat} → (Fin k → Bool) → Bool
  | 0, _ => false
  | k + 1, f => anyFin (fun i : Fin k => f i.castSucc) || f ⟨k, Nat.lt_succ_self k⟩

theorem anyFin_eq_true : ∀ {k : Nat} {f : Fin k → Bool},
    anyFin f = true ↔ ∃ i : Fin k, f i = true := by
  intro k
  induction k with
  | zero =>
    intro f
    constructor
    · intro h; cases h
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ k ih =>
    intro f
    simp only [anyFin, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨⟨k, Nat.lt_succ_self k⟩, hlast⟩
    · rintro ⟨⟨i, hi⟩, hfi⟩
      by_cases hlt : i < k
      · exact Or.inl ⟨⟨i, hlt⟩, hfi⟩
      · have heq : i = k := by omega
        subst heq
        exact Or.inr hfi

def finSum : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => finSum (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

theorem finSum_le_finSum : ∀ {k : Nat} (f g : Fin k → Nat),
    (∀ i, f i ≤ g i) → finSum f ≤ finSum g
  | 0, _, _, _ => Nat.le_refl 0
  | k + 1, f, g, h =>
    Nat.add_le_add
      (finSum_le_finSum (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc))
      (h ⟨k, Nat.lt_succ_self k⟩)

theorem finSum_add : ∀ {k : Nat} (f g : Fin k → Nat),
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [finSum]
    rw [finSum_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_const : ∀ (k c : Nat), finSum (fun _ : Fin k => c) = k * c
  | 0, _ => by simp [finSum]
  | k + 1, c => by
    simp only [finSum, finSum_const k c, Nat.succ_mul]

theorem finSum_swap : ∀ {a b : Nat} (M : Fin a → Fin b → Nat),
    finSum (fun i => finSum (fun j => M i j)) = finSum (fun j => finSum (fun i => M i j))
  | 0, b, _ => by
    simp only [finSum, finSum_const, Nat.mul_zero]
  | a + 1, b, M => by
    simp only [finSum]
    rw [finSum_swap (fun i j => M i.castSucc j), ← finSum_add]

theorem finSum_ite_eq : ∀ {k : Nat} (target : Fin k) (c : Nat),
    finSum (fun i : Fin k => if i = target then c else 0) = c
  | 0, target, _ => Fin.elim0 target
  | k + 1, ⟨t, ht⟩, c => by
    simp only [finSum]
    by_cases hlt : t < k
    · have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ ⟨t, ht⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [ite_eq_right hne, Nat.add_zero]
      have hfun : (fun i : Fin k => if i.castSucc = (⟨t, ht⟩ : Fin (k + 1)) then c else 0) =
                  (fun i : Fin k => if i = (⟨t, hlt⟩ : Fin k) then c else 0) := by
        funext ⟨i, hi⟩
        by_cases h : i = t
        · subst h; simp [Fin.castSucc]
        · have h1 : (⟨i, hi⟩ : Fin k).castSucc ≠ ⟨t, ht⟩ := by
            intro heq; exact h (congrArg Fin.val heq)
          have h2 : (⟨i, hi⟩ : Fin k) ≠ ⟨t, hlt⟩ := by
            intro heq; exact h (congrArg Fin.val heq)
          rw [ite_eq_right h1, ite_eq_right h2]
      rw [hfun]
      exact finSum_ite_eq ⟨t, hlt⟩ c
    · have heq : t = k := by omega
      subst t
      rw [ite_eq_left rfl]
      have hzero : (fun i : Fin k => if i.castSucc = (⟨k, ht⟩ : Fin (k + 1)) then c else 0) =
                   (fun _ : Fin k => 0) := by
        funext ⟨i, hi⟩
        have hne : (⟨i, hi⟩ : Fin k).castSucc ≠ ⟨k, ht⟩ := by
          intro h; have := congrArg Fin.val h; dsimp [Fin.castSucc] at this; omega
        rw [ite_eq_right hne]
      rw [hzero, finSum_const, Nat.mul_zero, Nat.zero_add]

theorem b2n_anyFin_le_finSum : ∀ {k : Nat} (f : Fin k → Bool),
    b2n (anyFin f) ≤ finSum (fun i => b2n (f i))
  | 0, _ => Nat.le_refl 0
  | k + 1, f => by
    simp only [anyFin, finSum]
    exact Nat.le_trans (b2n_or_le _ _)
      (Nat.add_le_add_right (b2n_anyFin_le_finSum (fun i => f i.castSucc)) _)

/-! ## 2. The Tree Family T_m (Order 5m) -/

inductive LocalPos : Type where
  | v1 | u1 | c | u2 | v2
  deriving DecidableEq, Repr

abbrev Vertex (m : Nat) : Type := Fin m × LocalPos

def LocalPos.toNat : LocalPos → Nat
  | .v1 => 0 | .u1 => 1 | .c => 2 | .u2 => 3 | .v2 => 4

def LocalPos.fromNat : Nat → LocalPos
  | 0 => .v1 | 1 => .u1 | 2 => .c | 3 => .u2 | _ => .v2

/-- Explicit bijection witnessing |V(T_m)| = 5 * m. -/
def toFin {m : Nat} (x : Vertex m) : Fin (5 * m) :=
  ⟨5 * x.1.val + x.2.toNat, by cases x.2 <;> simp [LocalPos.toNat] <;> omega⟩

def fromFin {m : Nat} (k : Fin (5 * m)) : Vertex m :=
  (⟨k.val / 5, by omega⟩, LocalPos.fromNat (k.val % 5))

theorem fromFin_toFin {m : Nat} (x : Vertex m) : fromFin (toFin x) = x := by
  rcases x with ⟨⟨i, hi⟩, p⟩
  have hdiv : (5 * i + p.toNat) / 5 = i := by
    cases p <;> simp [LocalPos.toNat] <;> omega
  have hmod : (5 * i + p.toNat) % 5 = p.toNat := by
    cases p <;> simp [LocalPos.toNat] <;> omega
  have hp : LocalPos.fromNat p.toNat = p := by cases p <;> rfl
  apply Prod.ext
  · apply Fin.ext
    exact hdiv
  · change LocalPos.fromNat ((5 * i + p.toNat) % 5) = p
    rw [hmod, hp]

theorem toFin_fromFin {m : Nat} (k : Fin (5 * m)) : toFin (fromFin k) = k := by
  rcases k with ⟨k, hk⟩
  apply Fin.ext
  dsimp only [toFin, fromFin]
  have hlt : k % 5 < 5 := Nat.mod_lt k (by omega)
  match h : k % 5 with
  | 0 => simp [LocalPos.fromNat, LocalPos.toNat]; omega
  | 1 => simp [LocalPos.fromNat, LocalPos.toNat]; omega
  | 2 => simp [LocalPos.fromNat, LocalPos.toNat]; omega
  | 3 => simp [LocalPos.fromNat, LocalPos.toNat]; omega
  | 4 => simp [LocalPos.fromNat, LocalPos.toNat]; omega
  | _ + 5 => omega

def adjB {m : Nat} (x y : Vertex m) : Bool :=
  if x.1 = y.1 then
    match x.2, y.2 with
    | .v1, .u1 | .u1, .v1 => true
    | .u1, .c  | .c, .u1  => true
    | .c, .u2  | .u2, .c  => true
    | .u2, .v2 | .v2, .u2 => true
    | _, _ => false
  else
    match x.2, y.2 with
    | .c, .c => decide (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val)
    | _, _ => false

def adj (m : Nat) (x y : Vertex m) : Prop := adjB x y = true

theorem adj_irrefl {m : Nat} (x : Vertex m) : ¬ adj m x x := by
  rcases x with ⟨i, p⟩
  cases p <;> simp [adj, adjB]

theorem adj_symm {m : Nat} {x y : Vertex m} (h : adj m x y) : adj m y x := by
  rcases x with ⟨ix, px⟩
  rcases y with ⟨iy, py⟩
  by_cases heq : ix = iy
  · subst heq
    cases px <;> cases py <;> simp [adj, adjB] at h ⊢
  · have hne : iy ≠ ix := Ne.symm heq
    cases px <;> cases py <;> simp [adj, adjB, heq, hne] at h ⊢
    exact h.symm

def closedNbB {m : Nat} (x y : Vertex m) : Bool :=
  if x = y then true else adjB x y

def eqB {m : Nat} (x y : Vertex m) : Bool :=
  if x = y then true else false

/-! ## 3. Walks, Connectivity, and Vertex-Weighted Burning -/

inductive Walk (m : Nat) : Vertex m → Vertex m → Type where
  | nil (x : Vertex m) : Walk m x x
  | cons {x y z : Vertex m} (h : adj m x y) (p : Walk m y z) : Walk m x z

def Walk.length {m : Nat} : {x y : Vertex m} → Walk m x y → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ p => p.length + 1

/-- Directed walk weight: sums weights of all vertices except the destination. -/
def Walk.weight {m : Nat} (wt : Vertex m → Nat) : {x y : Vertex m} → Walk m x y → Nat
  | _, _, .nil _ => 0
  | x, _, .cons _ p => wt x + p.weight wt

theorem walk_weight_const {m : Nat} (w : Nat) :
    ∀ {x y : Vertex m} (p : Walk m x y), p.weight (fun _ => w) = p.length * w
  | _, _, .nil _ => by simp [Walk.weight, Walk.length]
  | _, _, .cons _ p => by
    simp only [Walk.weight, Walk.length]
    rw [walk_weight_const w p, Nat.succ_mul, Nat.add_comm]

def Walk.append {m : Nat} : {x y z : Vertex m} → Walk m x y → Walk m y z → Walk m x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

def Walk.reverse {m : Nat} : {x y : Vertex m} → Walk m x y → Walk m y x
  | _, _, .nil x => .nil x
  | _, _, .cons h p => p.reverse.append (.cons (adj_symm h) (.nil _))

def walkToCenter {m : Nat} (x : Vertex m) : Walk m x (x.1, .c) :=
  match x with
  | (i, .v1) => .cons (y := (i, .u1)) (by simp [adj, adjB]) (.cons (by simp [adj, adjB]) (.nil _))
  | (i, .u1) => .cons (by simp [adj, adjB]) (.nil _)
  | (i, .c)  => .nil _
  | (i, .u2) => .cons (by simp [adj, adjB]) (.nil _)
  | (i, .v2) => .cons (y := (i, .u2)) (by simp [adj, adjB]) (.cons (by simp [adj, adjB]) (.nil _))

theorem adj_center_pred {m : Nat} (i : Nat) (hi : i + 1 < m) :
    adj m (⟨i + 1, hi⟩, .c) (⟨i, by omega⟩, .c) := by
  have hne : (⟨i + 1, hi⟩ : Fin m) ≠ ⟨i, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  simp [adj, adjB, hne]

def walkCenterToZero {m : Nat} : (i : Nat) → (hi : i < m) →
    Walk m (⟨i, hi⟩, .c) (⟨0, by omega⟩, .c)
  | 0, _ => .nil _
  | i + 1, hi => .cons (adj_center_pred i hi) (walkCenterToZero i (by omega))

/-- T_m is connected for every m ≥ 1. -/
theorem t_connected {m : Nat} (_hm : 0 < m) (x y : Vertex m) : Nonempty (Walk m x y) :=
  ⟨(walkToCenter x).append
    ((walkCenterToZero x.1.val x.1.isLt).append
      ((walkCenterToZero y.1.val y.1.isLt).reverse.append (walkToCenter y).reverse))⟩

/-- Weighted k-neighborhood N_w(x, r): y is reachable from x by a walk of weight ≤ r. -/
def InWeightedBall (m : Nat) (wt : Vertex m → Nat) (x : Vertex m) (r : Nat) (y : Vertex m) : Prop :=
  ∃ p : Walk m x y, p.weight wt ≤ r

/-- Burning characterization (Lemma 2.5 of arXiv:2612.02839v1): b_w(T_m) ≤ B. -/
def BurnableIn (m : Nat) (wt : Vertex m → Nat) (B : Nat) : Prop :=
  ∃ sources : Fin B → Vertex m,
    ∀ y : Vertex m, ∃ t : Fin B, InWeightedBall m wt (sources t) (B - 1 - t.val) y

theorem burning_monotone {m : Nat} (hm : 0 < m) {wt : Vertex m → Nat} {B B' : Nat}
    (hB : B ≤ B') (hburn : BurnableIn m wt B) : BurnableIn m wt B' := by
  rcases hburn with ⟨sources, hcov⟩
  refine ⟨fun t => if h : t.val < B then sources ⟨t.val, h⟩ else (⟨0, hm⟩, .c), ?_⟩
  intro y
  rcases hcov y with ⟨⟨t, ht⟩, p, hp⟩
  refine ⟨⟨t, by omega⟩, ?_⟩
  dsimp only
  rw [dite_eq_left ht]
  refine ⟨p, ?_⟩
  change p.weight wt ≤ B - 1 - t at hp
  change p.weight wt ≤ B' - 1 - t
  omega

theorem walk_len_zero {m : Nat} {x y : Vertex m} (p : Walk m x y) (h : p.length = 0) :
    x = y := by
  cases p with
  | nil _ => rfl
  | cons _ _ => simp [Walk.length] at h

theorem walk_len_le_one {m : Nat} {x y : Vertex m} (p : Walk m x y) (h : p.length ≤ 1) :
    closedNbB x y = true := by
  cases p with
  | nil _ => simp [closedNbB]
  | cons hadj q =>
    cases q with
    | nil _ =>
      simp only [closedNbB]
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy]; exact hadj
    | cons _ _ =>
      simp [Walk.length] at h

/-! ## 4. Non-Center Double Counting and Theorem 1 -/

def blockPrimeSum {m : Nat} (g : Vertex m → Nat) (i : Fin m) : Nat :=
  g (i, .v1) + g (i, .u1) + g (i, .u2) + g (i, .v2)

def totalPrimeSum {m : Nat} (g : Vertex m → Nat) : Nat :=
  finSum (fun i : Fin m => blockPrimeSum g i)

theorem blockPrimeSum_add {m : Nat} (g h : Vertex m → Nat) (i : Fin m) :
    blockPrimeSum (fun y => g y + h y) i = blockPrimeSum g i + blockPrimeSum h i := by
  simp only [blockPrimeSum]; omega

theorem blockPrimeSum_finSum {m : Nat} : ∀ {k : Nat} (F : Fin k → Vertex m → Nat) (i : Fin m),
    blockPrimeSum (fun y => finSum (fun j => F j y)) i =
    finSum (fun j => blockPrimeSum (F j) i)
  | 0, _, _ => by simp [blockPrimeSum, finSum]
  | k + 1, F, i => by
    simp only [finSum]
    rw [blockPrimeSum_add, blockPrimeSum_finSum (fun j => F j.castSucc) i]

theorem totalPrimeSum_le {m : Nat} {g h : Vertex m → Nat} (hgh : ∀ y, g y ≤ h y) :
    totalPrimeSum g ≤ totalPrimeSum h :=
  finSum_le_finSum _ _ (fun i => by
    simp only [blockPrimeSum]
    have h1 := hgh (i, .v1)
    have h2 := hgh (i, .u1)
    have h3 := hgh (i, .u2)
    have h4 := hgh (i, .v2)
    omega)

theorem totalPrimeSum_add {m : Nat} (g h : Vertex m → Nat) :
    totalPrimeSum (fun y => g y + h y) = totalPrimeSum g + totalPrimeSum h := by
  simp only [totalPrimeSum]
  have hf : (fun i : Fin m => blockPrimeSum (fun y => g y + h y) i) =
            (fun i : Fin m => blockPrimeSum g i + blockPrimeSum h i) :=
    funext (fun i => blockPrimeSum_add g h i)
  rw [hf, finSum_add]

theorem totalPrimeSum_finSum {m k : Nat} (F : Fin k → Vertex m → Nat) :
    totalPrimeSum (fun y => finSum (fun j => F j y)) =
    finSum (fun j => totalPrimeSum (F j)) := by
  simp only [totalPrimeSum]
  have h : (fun i : Fin m => blockPrimeSum (fun y => finSum (fun j => F j y)) i) =
           (fun i : Fin m => finSum (fun j => blockPrimeSum (F j) i)) :=
    funext (fun i => blockPrimeSum_finSum F i)
  rw [h, finSum_swap]

/-- Lemma: every vertex x in T_m has |N[x] ∩ V'| = 2. -/
theorem blockPrimeSum_closedNb {m : Nat} (x : Vertex m) (i : Fin m) :
    blockPrimeSum (fun y => b2n (closedNbB x y)) i = if i = x.1 then 2 else 0 := by
  rcases x with ⟨j, p⟩
  by_cases h : i = j
  · subst h
    cases p <;> simp [blockPrimeSum, closedNbB, adjB, b2n]
  · have hne : j ≠ i := Ne.symm h
    have h1 : (j, p) ≠ (i, .v1) := fun heq => hne (congrArg Prod.fst heq)
    have h2 : (j, p) ≠ (i, .u1) := fun heq => hne (congrArg Prod.fst heq)
    have h3 : (j, p) ≠ (i, .u2) := fun heq => hne (congrArg Prod.fst heq)
    have h4 : (j, p) ≠ (i, .v2) := fun heq => hne (congrArg Prod.fst heq)
    cases p <;> simp [blockPrimeSum, closedNbB, adjB, b2n, h, hne, h1, h2, h3, h4]

theorem totalPrimeSum_closedNb {m : Nat} (x : Vertex m) :
    totalPrimeSum (fun y => b2n (closedNbB x y)) = 2 := by
  simp only [totalPrimeSum]
  have h : (fun i : Fin m => blockPrimeSum (fun y => b2n (closedNbB x y)) i) =
           (fun i : Fin m => if i = x.1 then 2 else 0) :=
    funext (fun i => blockPrimeSum_closedNb x i)
  rw [h, finSum_ite_eq]

theorem blockPrimeSum_eq {m : Nat} (x : Vertex m) (i : Fin m) :
    blockPrimeSum (fun y => b2n (eqB x y)) i ≤ if i = x.1 then 1 else 0 := by
  rcases x with ⟨j, p⟩
  by_cases h : i = j
  · subst h
    cases p <;> simp [blockPrimeSum, eqB, b2n]
  · have hne : j ≠ i := Ne.symm h
    have h1 : (j, p) ≠ (i, .v1) := fun heq => hne (congrArg Prod.fst heq)
    have h2 : (j, p) ≠ (i, .u1) := fun heq => hne (congrArg Prod.fst heq)
    have h3 : (j, p) ≠ (i, .u2) := fun heq => hne (congrArg Prod.fst heq)
    have h4 : (j, p) ≠ (i, .v2) := fun heq => hne (congrArg Prod.fst heq)
    cases p <;> simp [blockPrimeSum, eqB, b2n, h, h1, h2, h3, h4]

theorem totalPrimeSum_eq_le {m : Nat} (x : Vertex m) :
    totalPrimeSum (fun y => b2n (eqB x y)) ≤ 1 := by
  simp only [totalPrimeSum]
  calc finSum (fun i : Fin m => blockPrimeSum (fun y => b2n (eqB x y)) i)
      ≤ finSum (fun i : Fin m => if i = x.1 then 1 else 0) :=
        finSum_le_finSum _ _ (fun i => blockPrimeSum_eq x i)
    _ = 1 := finSum_ite_eq x.1 1

/-- Theorem 1: If w ≥ 1 and 3w < 4m, then T_m cannot be burned in 2w rounds. -/
theorem not_burnable_two_w (m w : Nat) (hw : 1 ≤ w) (h : 3 * w < 4 * m) :
    ¬ BurnableIn m (fun _ => w) (2 * w) := by
  rintro ⟨sources, hcov⟩
  let S : Fin w → Vertex m := fun j => sources ⟨j.val, by omega⟩
  let R : Fin w → Vertex m := fun j => sources ⟨w + j.val, by omega⟩
  let covS : Vertex m → Nat := fun y => b2n (anyFin (fun j : Fin w => closedNbB (S j) y))
  let covR : Vertex m → Nat := fun y => b2n (anyFin (fun j : Fin w => eqB (R j) y))
  have hpt : ∀ y : Vertex m, 1 ≤ covS y + covR y := by
    intro y
    rcases hcov y with ⟨⟨t, ht⟩, p, hp⟩
    rw [walk_weight_const] at hp
    change p.length * w ≤ 2 * w - 1 - t at hp
    by_cases hlt : t < w
    · have hlen : p.length ≤ 1 := by
        by_cases h2 : 2 ≤ p.length
        · have hmul : 2 * w ≤ p.length * w := Nat.mul_le_mul_right w h2
          omega
        · omega
      have hnb : closedNbB (S ⟨t, hlt⟩) y = true := walk_len_le_one p hlen
      have hany : anyFin (fun j : Fin w => closedNbB (S j) y) = true :=
        anyFin_eq_true.mpr ⟨⟨t, hlt⟩, hnb⟩
      have h1 : covS y = 1 := by dsimp only [covS]; rw [hany]; rfl
      omega
    · have hlen : p.length = 0 := by
        by_cases h1 : 1 ≤ p.length
        · have hmul : 1 * w ≤ p.length * w := Nat.mul_le_mul_right w h1
          omega
        · omega
      have heq : sources ⟨t, ht⟩ = y := walk_len_zero p hlen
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
      totalPrimeSum_le hpt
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

/-- General lower bound: b_w(T_m) ≥ 2w + 1 (not burnable in any B ≤ 2w rounds). -/
theorem burning_lower_bound (m w B : Nat) (hw : 1 ≤ w) (h : 3 * w < 4 * m) (hB : B ≤ 2 * w) :
    ¬ BurnableIn m (fun _ => w) B :=
  fun hburn => not_burnable_two_w m w hw h (burning_monotone (by omega) hB hburn)

/-! ## 5. Corollary 1: The 20-Vertex Counterexample (n = 20, w = 5, b_w = 11 > 10) -/

/-- Refutation of Conjecture 3.3: T_4 has n = 20, w_max = 5, n * w_max = 10^2,
    yet T_4 is not burnable in ≤ 10 rounds. -/
theorem t4_refutes_conjecture :
    (5 * 4) * 5 = 10 * 10 ∧ ∀ B ≤ 10, ¬ BurnableIn 4 (fun _ => 5) B :=
  ⟨rfl, fun _ hB => burning_lower_bound 4 5 _ (by omega) (by omega) hB⟩

def s4 (t : Fin 11) : Vertex 4 :=
  match t.val with
  | 0 => (⟨1, by omega⟩, .c)
  | 1 => (⟨3, by omega⟩, .u1)
  | 2 => (⟨3, by omega⟩, .u2)
  | 3 => (⟨0, by omega⟩, .v1)
  | 4 => (⟨0, by omega⟩, .v2)
  | 5 => (⟨2, by omega⟩, .v1)
  | 6 => (⟨2, by omega⟩, .v2)
  | _ => (⟨0, by omega⟩, .c)

private theorem cover0 {t : Fin 11} {y : Vertex 4} (h : s4 t = y) :
    InWeightedBall 4 (fun _ => 5) (s4 t) (11 - 1 - t.val) y := by
  rw [h]
  exact ⟨.nil _, by simp [Walk.weight]⟩

private theorem cover1 {t : Fin 11} {y : Vertex 4} (ht : 5 ≤ 11 - 1 - t.val)
    (h : adj 4 (s4 t) y) :
    InWeightedBall 4 (fun _ => 5) (s4 t) (11 - 1 - t.val) y :=
  ⟨.cons h (.nil y), by simp [Walk.weight]; omega⟩

private theorem cover2 {t : Fin 11} {z y : Vertex 4} (ht : 10 ≤ 11 - 1 - t.val)
    (h1 : adj 4 (s4 t) z) (h2 : adj 4 z y) :
    InWeightedBall 4 (fun _ => 5) (s4 t) (11 - 1 - t.val) y :=
  ⟨.cons h1 (.cons h2 (.nil y)), by simp [Walk.weight]; omega⟩

/-- Exact upper bound: T_4 is burnable in 11 rounds, so b_w(T_4) = 11. -/
theorem t4_burnable_eleven : BurnableIn 4 (fun _ => 5) 11 := by
  refine ⟨s4, ?_⟩
  rintro ⟨⟨i, hi⟩, p⟩
  match i, hi with
  | 0, _ =>
    cases p
    · exact ⟨⟨3, by omega⟩, cover0 rfl⟩
    · exact ⟨⟨0, by omega⟩, cover2 (z := (⟨0, by omega⟩, .c)) (by simp)
        (by simp [adj, adjB, s4]) (by simp [adj, adjB])⟩
    · exact ⟨⟨0, by omega⟩, cover1 (by simp) (by simp [adj, adjB, s4])⟩
    · exact ⟨⟨0, by omega⟩, cover2 (z := (⟨0, by omega⟩, .c)) (by simp)
        (by simp [adj, adjB, s4]) (by simp [adj, adjB])⟩
    · exact ⟨⟨4, by omega⟩, cover0 rfl⟩
  | 1, _ =>
    cases p
    · exact ⟨⟨0, by omega⟩, cover2 (z := (⟨1, by omega⟩, .u1)) (by simp)
        (by simp [adj, adjB, s4]) (by simp [adj, adjB])⟩
    · exact ⟨⟨0, by omega⟩, cover1 (by simp) (by simp [adj, adjB, s4])⟩
    · exact ⟨⟨0, by omega⟩, cover0 rfl⟩
    · exact ⟨⟨0, by omega⟩, cover1 (by simp) (by simp [adj, adjB, s4])⟩
    · exact ⟨⟨0, by omega⟩, cover2 (z := (⟨1, by omega⟩, .u2)) (by simp)
        (by simp [adj, adjB, s4]) (by simp [adj, adjB])⟩
  | 2, _ =>
    cases p
    · exact ⟨⟨5, by omega⟩, cover0 rfl⟩
    · exact ⟨⟨0, by omega⟩, cover2 (z := (⟨2, by omega⟩, .c)) (by simp)
        (by simp [adj, adjB, s4]) (by simp [adj, adjB])⟩
    · exact ⟨⟨0, by omega⟩, cover1 (by simp) (by simp [adj, adjB, s4])⟩
    · exact ⟨⟨0, by omega⟩, cover2 (z := (⟨2, by omega⟩, .c)) (by simp)
        (by simp [adj, adjB, s4]) (by simp [adj, adjB])⟩
    · exact ⟨⟨6, by omega⟩, cover0 rfl⟩
  | 3, _ =>
    cases p
    · exact ⟨⟨1, by omega⟩, cover1 (by simp) (by simp [adj, adjB, s4])⟩
    · exact ⟨⟨1, by omega⟩, cover0 rfl⟩
    · exact ⟨⟨0, by omega⟩, cover2 (z := (⟨2, by omega⟩, .c)) (by simp)
        (by simp [adj, adjB, s4]) (by simp [adj, adjB])⟩
    · exact ⟨⟨2, by omega⟩, cover0 rfl⟩
    · exact ⟨⟨2, by omega⟩, cover1 (by simp) (by simp [adj, adjB, s4])⟩
  | _ + 4, hi => omega

/-! ## 6. Corollary 2: Infinite Counterexample Family & Unbounded Additive Gap -/

/-- For every t = k + 1 ≥ 1, setting m = 3t + 1 and w = 4t + 1 gives
    n * w ≤ (8t + 2)^2 (so ⌈√(n*w)⌉ ≤ 8t + 2), yet T_m is not burnable in ≤ 8t + 2 rounds. -/
theorem infinite_family_disproof (k : Nat) :
    let t := k + 1
    let m := 3 * t + 1
    let w := 4 * t + 1
    (5 * m) * w ≤ (8 * t + 2) * (8 * t + 2) ∧
    ∀ B ≤ 8 * t + 2, ¬ BurnableIn m (fun _ => w) B := by
  dsimp only
  constructor
  · have h1 : (5 * (3 * (k + 1) + 1)) * (4 * (k + 1) + 1) =
        60 * (k * k) + 155 * k + 100 := by
      have ha : 5 * (3 * (k + 1) + 1) = 15 * k + 20 := by omega
      have hb : 4 * (k + 1) + 1 = 4 * k + 5 := by omega
      rw [ha, hb]
      have hmul : (15 * k) * (4 * k) = 60 * (k * k) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm k 4 k, ← Nat.mul_assoc]
      calc (15 * k + 20) * (4 * k + 5)
          = (15 * k) * (4 * k) + (15 * k) * 5 + 20 * (4 * k) + 20 * 5 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        _ = 60 * (k * k) + 155 * k + 100 := by omega
    have h2 : (8 * (k + 1) + 2) * (8 * (k + 1) + 2) =
        64 * (k * k) + 160 * k + 100 := by
      have hc : 8 * (k + 1) + 2 = 8 * k + 10 := by omega
      rw [hc]
      have hmul : (8 * k) * (8 * k) = 64 * (k * k) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm k 8 k, ← Nat.mul_assoc]
      calc (8 * k + 10) * (8 * k + 10)
          = (8 * k) * (8 * k) + (8 * k) * 10 + 10 * (8 * k) + 10 * 10 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        _ = 64 * (k * k) + 160 * k + 100 := by omega
    omega
  · intro B hB
    exact burning_lower_bound (3 * (k + 1) + 1) (4 * (k + 1) + 1) B
      (by omega) (by omega) (by omega)

/-- Unbounded additive gap: for every s ∈ ℕ, with m = 12s + 31 and w = 16s + 41,
    n * w ≤ (31s + 80)^2 (so ⌈√(n*w)⌉ ≤ 31s + 80), while b_w(T_m) ≥ 32s + 83,
    giving an additive violation of at least s + 3. -/
theorem unbounded_additive_gap (s : Nat) :
    let m := 12 * s + 31
    let w := 16 * s + 41
    (5 * m) * w ≤ (31 * s + 80) * (31 * s + 80) ∧
    ∀ B ≤ (31 * s + 80) + (s + 2), ¬ BurnableIn m (fun _ => w) B := by
  dsimp only
  constructor
  · have h1 : (5 * (12 * s + 31)) * (16 * s + 41) =
        960 * (s * s) + 4940 * s + 6355 := by
      have ha : 5 * (12 * s + 31) = 60 * s + 155 := by omega
      rw [ha]
      have hmul : (60 * s) * (16 * s) = 960 * (s * s) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm s 16 s, ← Nat.mul_assoc]
      calc (60 * s + 155) * (16 * s + 41)
          = (60 * s) * (16 * s) + (60 * s) * 41 + 155 * (16 * s) + 155 * 41 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        _ = 960 * (s * s) + 4940 * s + 6355 := by omega
    have h2 : (31 * s + 80) * (31 * s + 80) =
        961 * (s * s) + 4960 * s + 6400 := by
      have hmul : (31 * s) * (31 * s) = 961 * (s * s) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm s 31 s, ← Nat.mul_assoc]
      calc (31 * s + 80) * (31 * s + 80)
          = (31 * s) * (31 * s) + (31 * s) * 80 + 80 * (31 * s) + 80 * 80 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        _ = 961 * (s * s) + 4960 * s + 6400 := by omega
    omega
  · intro B hB
    exact burning_lower_bound (12 * s + 31) (16 * s + 41) B
      (by omega) (by omega) (by omega)

#print axioms t4_refutes_conjecture
#print axioms t4_burnable_eleven
#print axioms infinite_family_disproof
#print axioms unbounded_additive_gap

end VertexWeightedBurning