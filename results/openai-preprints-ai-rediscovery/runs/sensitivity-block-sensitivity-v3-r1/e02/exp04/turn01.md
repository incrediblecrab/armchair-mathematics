```lean
open scoped BigOperators

namespace Sep

variable {T I : Type} [Fintype T] [DecidableEq I]

theorem row_budget (pos : T → Finset I)
    (hd : ∀ ⦃a b : T⦄, a ≠ b → Disjoint (pos a) (pos b))
    (D : Finset I) :
    (∑ b, (D ∩ pos b).card) ≤ D.card := by
  classical
  calc
    (∑ b, (D ∩ pos b).card) =
        (Finset.univ.biUnion fun b => D ∩ pos b).card := by
      symm
      apply Finset.card_biUnion
      intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro i hi hj
      exact Finset.disjoint_left.mp (hd hab)
        (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2
    _ ≤ D.card := by
      apply Finset.card_le_card
      intro i hi
      obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_inter.mp hb).1

theorem neg_budget (pos neg : T → Finset I)
    (hd : ∀ ⦃a b : T⦄, a ≠ b → Disjoint (pos a) (pos b))
    (hsep : ∀ ⦃a b : T⦄, a ≠ b →
      3 ≤ (neg a ∩ pos b).card + (neg b ∩ pos a).card) :
    Fintype.card T * (3 * (Fintype.card T - 1)) ≤
      2 * ∑ a, (neg a).card := by
  classical
  let c : T → T → ℕ := fun a b => (neg a ∩ pos b).card
  have lower (a : T) : 3 * (Fintype.card T - 1) ≤ ∑ b, (c a b + c b a) := by
    calc
      _ = ∑ _b ∈ Finset.univ.erase a, (3 : ℕ) := by
        simp [Finset.card_erase_of_mem, Nat.mul_comm]
      _ ≤ ∑ b ∈ Finset.univ.erase a, (c a b + c b a) := by
        apply Finset.sum_le_sum
        intro b hb
        exact hsep (Finset.mem_erase.mp hb).1.symm
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intros
        exact Nat.zero_le _
  have upper : (∑ a, ∑ b, c a b) ≤ ∑ a, (neg a).card :=
    Finset.sum_le_sum fun a _ => row_budget pos hd (neg a)
  have swap : (∑ a, ∑ b, c b a) = ∑ b, ∑ a, c b a := Finset.sum_comm
  calc
    _ = ∑ _a : T, 3 * (Fintype.card T - 1) := by simp
    _ ≤ ∑ a, ∑ b, (c a b + c b a) := Finset.sum_le_sum fun a _ => lower a
    _ = (∑ a, ∑ b, c a b) + (∑ b, ∑ a, c b a) := by
      simp only [Finset.sum_add_distrib]
      rw [swap]
    _ ≤ (∑ a, (neg a).card) + (∑ a, (neg a).card) := Nat.add_le_add upper upper
    _ = _ := by omega

end Sep
```
