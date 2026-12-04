```lean
namespace AddressANF

abbrev F := ZMod 2

def eval {I : Type} (c : Finset I → F) (x : Finset I) : F :=
  ∑ U ∈ x.powerset, c U

def table {I J : Type} (c : Finset I → Finset J → F)
    (a : Finset I) (z : Finset J) : F :=
  eval (fun U => eval (c U) z) a

def DegreeLE {I J : Type} (c : Finset I → Finset J → F) (d : ℕ) : Prop :=
  ∀ U T, d < U.card + T.card → c U T = 0

theorem coeff_zero {I : Type} (c : Finset I → F)
    (hz : ∀ a, eval c a = 0) : ∀ U, c U = 0 := by
  classical
  have aux (n : ℕ) : ∀ U : Finset I, U.card = n → c U = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hu
      have top : eval c U = c U := by
        unfold eval
        apply Finset.sum_eq_single_of_mem U (Finset.mem_powerset.mpr Finset.Subset.rfl)
        intro V hV hne
        have sub : V ⊆ U := Finset.mem_powerset.mp hV
        have lt : V.card < U.card := Finset.card_lt_card (lt_of_le_of_ne sub hne)
        exact ih V.card (lt_of_lt_of_eq lt hu) V rfl
      exact top.symm.trans (hz U)
  exact fun U => aux U.card U rfl

def column {I J : Type} (c : Finset I → Finset J → F)
    (a : Finset I) (T : Finset J) : F := eval (fun U => c U T) a

theorem column_eval {I J : Type} (c : Finset I → Finset J → F)
    (a : Finset I) (z : Finset J) : eval (column c a) z = table c a z := by
  classical
  unfold column table eval
  exact Finset.sum_comm

-- Swap pivot layers so that one frozen mark has color zero. The top
-- exterior coefficient is independent of address, and thus vanishes
-- on *every* column, not only on the marked one.
theorem degree_drop {I J : Type} (c : Finset I → Finset J → F)
    (d : ℕ) (deg : DegreeLE c d) (mark : Finset I)
    (frozen : ∀ z, table c mark z = 0) :
    ∀ a T, d ≤ T.card → column c a T = 0 := by
  classical
  have hz := coeff_zero (column c mark) (fun z => (column_eval c mark z).trans (frozen z))
  intro a T hT
  have high (b : Finset I) : column c b T = c ∅ T := by
    unfold column eval
    apply Finset.sum_eq_single_of_mem ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))
    intro U _ hU
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
    exact deg U T (by omega)
  exact (high a).trans ((high mark).symm.trans (hz T))

variable {I J : Type} [Fintype I] [Fintype J]

noncomputable def marks (c : Finset I → Finset J → F) (z : Finset J) : Finset (Finset I) :=
  Finset.univ.filter fun a => table c a z ≠ 0

theorem graph_of_minimum (c : Finset I → Finset J → F)
    (deg : DegreeLE c (Fintype.card I)) (top : c Finset.univ ∅ ≠ 0)
    (weight : (∑ z : Finset J, (marks c z).card) ≤ Fintype.card (Finset J)) :
    ∃ addr : Finset J → Finset I, ∀ a z, table c a z ≠ 0 ↔ a = addr z := by
  classical
  have positive (z : Finset J) : 1 ≤ (marks c z).card := by
    by_contra! h
    have empty := Finset.card_eq_zero.mp (show (marks c z).card = 0 by omega)
    have hz (a : Finset I) : table c a z = 0 := by
      by_contra hn
      have mem : a ∈ marks c z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
      rw [empty] at mem
      exact Finset.notMem_empty _ mem
    have vanish := coeff_zero (fun U => eval (c U) z) hz Finset.univ
    have high : eval (c Finset.univ) z = c Finset.univ ∅ := by
      unfold eval
      apply Finset.sum_eq_single_of_mem ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))
      intro T _ hT
      apply deg
      rw [Finset.card_univ]
      have ht := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
      omega
    exact top (high.symm.trans vanish)
  have size (z : Finset J) : (marks c z).card = 1 := by
    by_contra h
    have lt : 1 < (marks c z).card := lt_of_le_of_ne (positive z) (Ne.symm h)
    have strict := Finset.sum_lt_sum
      (s := (Finset.univ : Finset (Finset J))) (f := fun _ => 1)
      (g := fun w => (marks c w).card)
      (fun w _ => positive w) ⟨z, Finset.mem_univ _, lt⟩
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at strict
    omega
  choose addr spec using fun z => Finset.card_eq_one.mp (size z)
  refine ⟨addr, fun a z => ?_⟩
  have mem : a ∈ marks c z ↔ table c a z ≠ 0 := by simp [marks]
  rw [← mem, spec z, Finset.mem_singleton]

end AddressANF
```
