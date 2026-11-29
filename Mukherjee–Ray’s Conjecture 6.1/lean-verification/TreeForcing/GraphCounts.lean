import TreeForcing.GraphArms

namespace TreeForcing
namespace ArmModel

open scoped BigOperators

variable {p : ℕ} (M : ArmModel p)

local instance : Fintype M.Vertex :=
  inferInstanceAs (Fintype (Fin M.coreSize ⊕ (Σ i : Fin p, Fin (M.length i))))

noncomputable local instance (s : Fin p → ℕ) : Fintype (M.prefixSet s) :=
  Fintype.ofFinite _

/-- Selecting a prefix of each arm gives precisely these individual vertices. -/
def prefixVertexEquiv (s : Fin p → ℕ) (hs : ∀ i, s i ≤ M.length i) :
    {v : M.Vertex // v ∈ M.prefixSet s} ≃
      (Fin M.coreSize ⊕ (Σ i : Fin p, Fin (s i))) where
  toFun v := match v with
    | ⟨.inl u, _⟩ => .inl u
    | ⟨.inr ⟨i, k⟩, hk⟩ => .inr ⟨i, ⟨k.val, hk⟩⟩
  invFun v := match v with
    | .inl u => ⟨.inl u, trivial⟩
    | .inr ⟨i, k⟩ =>
      ⟨.inr ⟨i, ⟨k.val, lt_of_lt_of_le k.isLt (hs i)⟩⟩, k.isLt⟩
  left_inv := by
    intro v
    rcases v with ⟨v, hv⟩
    cases v with
    | inl u => rfl
    | inr v =>
      rcases v with ⟨i, k⟩
      rfl
  right_inv := by
    intro v
    cases v with
    | inl u => rfl
    | inr v =>
      rcases v with ⟨i, k⟩
      rfl

theorem prefixSet_card (s : Fin p → ℕ) (hs : ∀ i, s i ≤ M.length i) :
    Nat.card {v : M.Vertex // v ∈ M.prefixSet s} = M.coreSize + ∑ i, s i := by
  classical
  rw [Nat.card_congr (M.prefixVertexEquiv s hs)]
  simp [Nat.card_eq_fintype_card]

theorem prefixSet_toFinset_card (s : Fin p → ℕ) (hs : ∀ i, s i ≤ M.length i) :
    (M.prefixSet s).toFinset.card = M.coreSize + ∑ i, s i := by
  classical
  simpa only [Set.toFinset_card, Nat.card_eq_fintype_card] using M.prefixSet_card s hs

theorem prefixSet_injective_of_le {s t : Fin p → ℕ}
    (hs : ∀ i, s i ≤ M.length i) (ht : ∀ i, t i ≤ M.length i)
    (heq : M.prefixSet s = M.prefixSet t) : s = t := by
  funext i
  by_contra hne
  have hlt : s i < t i ∨ t i < s i := by omega
  rcases hlt with hlt | hlt
  · let k : Fin (M.length i) := ⟨s i, lt_of_lt_of_le hlt (ht i)⟩
    have hm : Sum.inr ⟨i, k⟩ ∈ M.prefixSet t := hlt
    rw [← heq] at hm
    change s i < s i at hm
    omega
  · let k : Fin (M.length i) := ⟨t i, lt_of_lt_of_le hlt (hs i)⟩
    have hm : Sum.inr ⟨i, k⟩ ∈ M.prefixSet s := hlt
    rw [heq] at hm
    change t i < t i at hm
    omega

private noncomputable def tuplesToGraphSets (H : SimpleGraph (Fin M.coreSize))
    (hH : H.Connected) (k : ℕ)
    (s : {s : Fin p → Fin (k + 1) //
      M.PrefixAdmissible (fun i => (s i).val) ∧
        M.coreSize + ∑ i, (s i).val = k}) :
    {S : Finset M.Vertex // S.card = k ∧ ConnectedForcing (M.armGraph H) (S : Set M.Vertex)} := by
  classical
  refine ⟨(M.prefixSet (fun i => (s.val i).val)).toFinset, ?_, ?_⟩
  · rw [M.prefixSet_toFinset_card _ s.property.1.1]
    exact s.property.2
  · simpa only [Set.coe_toFinset] using
      (M.prefixSet_connectedForcing_iff H hH _ s.property.1.1).mpr s.property.1

/-- This bridge counts genuine connected forcing vertex sets.  The hypothesis
is exactly the core-containment fact required to use the arm decomposition. -/
theorem graphCoefficient_eq_coefficient (H : SimpleGraph (Fin M.coreSize))
    (hH : H.Connected)
    (hcore : ∀ S : Set M.Vertex, ConnectedForcing (M.armGraph H) S →
      ∀ u : Fin M.coreSize, Sum.inl u ∈ S) (k : ℕ) :
    graphCoefficient (M.armGraph H) k = M.coefficient k := by
  classical
  unfold graphCoefficient coefficient
  have hinj : Function.Injective (M.tuplesToGraphSets H hH k) := by
    intro s t hst
    have hsets : M.prefixSet (fun i => (s.val i).val) =
        M.prefixSet (fun i => (t.val i).val) := by
      have heq := congrArg (fun S : Finset M.Vertex => (S : Set M.Vertex))
        (congrArg Subtype.val hst)
      simpa only [tuplesToGraphSets, Set.coe_toFinset] using heq
    have hvals := M.prefixSet_injective_of_le s.property.1.1 t.property.1.1 hsets
    apply Subtype.ext
    funext i
    exact Fin.ext (congrFun hvals i)
  have hsurj : Function.Surjective (M.tuplesToGraphSets H hH k) := by
    intro S
    obtain ⟨s, hs, hset⟩ := M.connectedSet_eq_prefix H (S.val : Set M.Vertex)
      S.property.2.1 (hcore _ S.property.2)
    have hadm : M.PrefixAdmissible s :=
      M.prefixSet_admissible_of_isZeroForcing H s hs (by
        rw [← hset]
        exact S.property.2.2)
    have hsize : M.coreSize + ∑ i, s i = k := by
      have hfin : (M.prefixSet s).toFinset = S.val := by
        apply Finset.coe_injective
        simpa only [Set.coe_toFinset] using hset.symm
      calc
        M.coreSize + ∑ i, s i = (M.prefixSet s).toFinset.card :=
          (M.prefixSet_toFinset_card s hs).symm
        _ = S.val.card := congrArg Finset.card hfin
        _ = k := S.property.1
    let st : Fin p → Fin (k + 1) := fun i => ⟨s i, by
      have hle : s i ≤ ∑ j, s j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
      omega⟩
    refine ⟨⟨st, hadm, hsize⟩, ?_⟩
    apply Subtype.ext
    apply Finset.coe_injective
    change ((M.prefixSet s).toFinset : Set M.Vertex) = (S.val : Set M.Vertex)
    simpa only [Set.coe_toFinset] using hset.symm
  exact (Fintype.card_of_bijective (f := M.tuplesToGraphSets H hH k) ⟨hinj, hsurj⟩).symm

end ArmModel
end TreeForcing
