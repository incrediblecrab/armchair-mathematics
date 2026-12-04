```lean
namespace IncFourCuts

def side (a : Fin 3) (x : Fin 4) : Bool :=
  decide (x.val = 0 ∨ x.val = a.val + 1)

def ways (S : Finset (Fin 4)) : Finset (Fin 3) :=
  Finset.univ.filter (fun a => ∀ x ∈ S, ∀ y ∈ S, side a x = side a y)

theorem one_block : ∀ S : Finset (Fin 4), (ways S).card * 3^S.card ≤ 9 := by
  decide

open scoped Classical in
noncomputable def compatible {I : Type} [Fintype I] (S : I → Finset (Fin 4)) :
    Finset (I → Fin 3) :=
  Finset.univ.filter (fun a => ∀ i, a i ∈ ways (S i))

theorem compatible_card {I : Type} [Fintype I] (S : I → Finset (Fin 4)) :
    (compatible S).card = ∏ i, (ways (S i)).card := by
  classical
  let e : ↥(compatible S) ≃ ((i : I) → ↥(ways (S i))) := {
    toFun := fun a i => ⟨a.val i, (Finset.mem_filter.mp a.property).2 i⟩
    invFun := fun a => ⟨fun i => (a i).val,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (a i).property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  simpa only [Fintype.card_pi, Fintype.card_coe] using Fintype.card_congr e

private theorem product_cost {I : Type} (S : I → Finset (Fin 4)) (B : Finset I) :
    (∏ i ∈ B, (ways (S i)).card) * 3^(∑ i ∈ B, (S i).card) ≤ 9^B.card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      pow_add, pow_succ]
    calc
      _ = ((ways (S i)).card * 3^(S i).card) *
          ((∏ j ∈ B, (ways (S j)).card) * 3^(∑ j ∈ B, (S j).card)) := by ring
      _ ≤ 9 * 9^B.card := Nat.mul_le_mul (one_block (S i)) ih
      _ = _ := Nat.mul_comm _ _

theorem incidence_cost {I : Type} [Fintype I] (S : I → Finset (Fin 4)) :
    (compatible S).card * 3^(∑ i, (S i).card) ≤ 9^(Fintype.card I) := by
  rw [compatible_card]
  exact product_cost S Finset.univ

theorem avoid_all {I T : Type} [Fintype I] (Q : Finset T)
    (S : T → I → Finset (Fin 4)) (k : ℕ)
    (hk : ∀ t ∈ Q, k ≤ ∑ i, (S t i).card)
    (hbudget : Q.card * 9^(Fintype.card I) < 3^(Fintype.card I) * 3^k) :
    ∃ a : I → Fin 3, ∀ t ∈ Q, a ∉ compatible (S t) := by
  classical
  by_contra! h
  have cover : (Finset.univ : Finset (I → Fin 3)) ⊆
      Q.biUnion (fun t => compatible (S t)) := by
    intro a _
    obtain ⟨t,ht,ha⟩ := h a
    exact Finset.mem_biUnion.mpr ⟨t,ht,ha⟩
  have hsum : 3^(Fintype.card I) ≤ ∑ t ∈ Q, (compatible (S t)).card := by
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using
      (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have hu := Nat.mul_le_mul_right (3^k) hsum
  rw [Finset.sum_mul] at hu
  have hcap : (∑ t ∈ Q, (compatible (S t)).card * 3^k) ≤
      Q.card * 9^(Fintype.card I) := calc
    _ ≤ ∑ _t ∈ Q, 9^(Fintype.card I) := Finset.sum_le_sum (fun t ht =>
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3) (hk t ht))).trans
        (incidence_cost (S t)))
    _ = _ := by simp
  exact (not_lt_of_ge (hu.trans hcap)) hbudget

end IncFourCuts
```
