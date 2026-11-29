import TreeForcing.GraphRealization
import TreeForcing.BalancedConstruction

namespace TreeForcing.ArmModel

set_option backward.isDefEq.respectTransparency false in
noncomputable def starRealization {p : ℕ} (hp : 3 ≤ p)
    (h : Fin p → ℕ) (hh : ∀ i, 0 < h i) : (star h hh).GraphRealization := by
  apply (star h hh).completeRealization (by change 1 ≤ 2; omega)
  intro u
  haveI : Subsingleton (Fin (star h hh).coreSize) := by
    change Subsingleton (Fin 1)
    infer_instance
  have he : (⊤ : SimpleGraph (Fin (star h hh).coreSize)) = ⊥ :=
    Subsingleton.elim _ _
  rw [he]
  exact star_core_neighbor_ge_three hp h hh u

noncomputable def realizationOfCoreOne {p : ℕ} (M : ArmModel p)
    (hc : M.coreSize = 1) (hp : 3 ≤ p) : M.GraphRealization := by
  rcases M with ⟨c, hcpos, attach, h, hh⟩
  change c = 1 at hc
  subst c
  have hatt : attach = fun _ => (0 : Fin 1) := by
    funext i
    exact Subsingleton.elim _ _
  subst attach
  exact starRealization hp h hh

set_option backward.isDefEq.respectTransparency false in
noncomputable def doubleRealization {q : ℕ} (hq : 2 ≤ q)
    (h : Fin (2 + q) → ℕ) (hh : ∀ i, 0 < h i) :
    (double h hh).GraphRealization :=
  (double h hh).completeRealization (by change 2 ≤ 2; omega)
    (double_core_neighbor_ge_three hq h hh)

noncomputable def doubleWitnessRealization (q n : ℕ) (hq : 2 ≤ q)
    (hn : 2 + q + 2 ≤ n) : (doubleWitness q n hn).GraphRealization := by
  unfold doubleWitness
  exact doubleRealization hq _ _

theorem exists_balanced_graph (p n : ℕ) (hp : 5 ≤ p) (hn : 2 * p + 1 ≤ n) :
    ∃ B : ArmModel p, B.order = n ∧ B.coreSize = 1 ∧
      (∃ t : ℕ, 2 ≤ t ∧ ∀ i, B.length i = t ∨ B.length i = t + 1) ∧
      Nonempty B.GraphRealization := by
  obtain ⟨B, horder, hcore, hbalance⟩ := exists_balanced p n hp hn
  exact ⟨B, horder, hcore, hbalance, ⟨realizationOfCoreOne B hcore (by omega)⟩⟩

theorem exists_double_graph {p n : ℕ} (hp : 5 ≤ p) (hn : p + 2 ≤ n) :
    ∃ D : ArmModel p, D.coreSize = 2 ∧ D.order = n ∧
      D.coefficient p = 2 * (p - 2) ∧ Nonempty D.GraphRealization := by
  obtain ⟨q, rfl⟩ : ∃ q, p = 2 + q := ⟨p - 2, by omega⟩
  have hq : 2 ≤ q := by omega
  refine ⟨doubleWitness q n hn, rfl, doubleWitness_order q n hn, ?_,
    ⟨doubleWitnessRealization q n hq hn⟩⟩
  rw [doubleWitness_coefficient q n (by omega) hn]
  congr 1
  omega

end TreeForcing.ArmModel
