```lean
namespace HereditaryGuards

open scoped BigOperators

variable {I : Type*} [DecidableEq I]

private def charge (w : I → I → ℕ) (A B : Finset I) : ℕ :=
  ∑ i ∈ A, ∑ j ∈ B, w i j

private theorem charge_left (w : I → I → ℕ) {A B : Finset I}
    (h : Disjoint A B) (D : Finset I) :
    charge w (A ∪ B) D = charge w A D + charge w B D := by
  unfold charge
  exact Finset.sum_union h

private theorem charge_right (w : I → I → ℕ) {A B : Finset I}
    (h : Disjoint A B) (D : Finset I) :
    charge w D (A ∪ B) = charge w D A + charge w D B := by
  simp only [charge, Finset.sum_union h, Finset.sum_add_distrib]

private theorem thin_charge (w : I → I → ℕ) (diag : ∀ i, w i i = 0)
    {D : Finset I} (hd : D.card ≤ 1) : charge w D D = 0 := by
  unfold charge
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  by_cases e : i = j
  · subst j
    exact diag i
  · have sub : ({i, j} : Finset I) ⊆ D := by
      intro k hk
      rcases (show k = i ∨ k = j by simpa using hk) with rfl | rfl <;> assumption
    have h := Finset.card_le_card sub
    have two : ({i, j} : Finset I).card = 2 := by simp [e]
    omega

private theorem cross_charge (w : I → I → ℕ) (A B : Finset I)
    (h : ∀ i ∈ A, ∀ j ∈ B, 2 ≤ w i j + w j i) :
    2 * A.card * B.card ≤ charge w A B + charge w B A := by
  calc
    2 * A.card * B.card = ∑ _i ∈ A, ∑ _j ∈ B, (2 : ℕ) := by
      simp [nsmul_eq_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    _ ≤ ∑ i ∈ A, ∑ j ∈ B, (w i j + w j i) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => h i hi j hj
    _ = charge w A B + charge w B A := by
      simp only [charge, Finset.sum_add_distrib]
      refine congrArg (fun z : ℕ => (∑ i ∈ A, ∑ j ∈ B, w i j) + z) ?_
      exact Finset.sum_comm

private theorem rigid_charge (w : I → I → ℕ) {T G : Finset I} {a : ℕ}
    (hn : T.Nonempty) (sub : G ⊆ T) (num : T.card ≤ G.card + a)
    (hit : ∀ j ∈ G, ∀ i ∈ T, i ≠ j → 1 ≤ w i j) :
    T.card * T.card + a ≤ charge w T T + (a + 1) * T.card := by
  cases hN : T.card with
  | zero =>
    have := Finset.card_pos.mpr hn
    omega
  | succ k =>
    have col (j : I) (hj : j ∈ G) : k ≤ ∑ i ∈ T, w i j := by
      calc
        k = ∑ _i ∈ T.erase j, (1 : ℕ) := by
          simp [Finset.card_erase_of_mem (sub hj), hN]
        _ ≤ ∑ i ∈ T.erase j, w i j := by
          apply Finset.sum_le_sum
          intro i hi
          exact hit j hj i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (by intros; exact Nat.zero_le _)
    have mass : G.card * k ≤ charge w T T := by
      calc
        G.card * k = ∑ _j ∈ G, k := by simp [nsmul_eq_mul]
        _ ≤ ∑ j ∈ G, ∑ i ∈ T, w i j := Finset.sum_le_sum col
        _ ≤ ∑ j ∈ T, ∑ i ∈ T, w i j :=
          Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; exact Nat.zero_le _)
        _ = charge w T T := by unfold charge; exact Finset.sum_comm
    have prod : (k + 1) * k ≤ (G.card + a) * k :=
      Nat.mul_le_mul_right k (by omega)
    nlinarith only [mass, prod]

/-- Count directed guard incidences without assuming row symmetry. In the split
case the two recursive families share the separator `D`; its internal charge
is zero. Thus both families can retain the separator without spending its
budget twice. With `a = s` and `g = (s-1)^2` this gives `s^2-s+1` rows. -/
theorem separator_packing_bound (S : Finset I) (w : I → I → ℕ) (a g : ℕ)
    (ha : 0 < a) (diag : ∀ i, w i i = 0)
    (cap : ∀ i ∈ S, (∑ j ∈ S, w i j) ≤ g)
    (rule : ∀ T ⊆ S, T.Nonempty →
      (∃ G ⊆ T, T.card ≤ G.card + a ∧
        ∀ j ∈ G, ∀ i ∈ T, i ≠ j → 1 ≤ w i j) ∨
      (∃ A B D : Finset I, T = (A ∪ B) ∪ D ∧
        A.Nonempty ∧ B.Nonempty ∧ D.card ≤ 1 ∧
        Disjoint A B ∧ Disjoint A D ∧ Disjoint B D ∧
        ∀ i ∈ A, ∀ j ∈ B, 2 ≤ w i j + w j i)) :
    S.card ≤ a + g := by
  have bound : ∀ n : ℕ, ∀ T : Finset I, T ⊆ S → T.card = n → T.Nonempty →
      T.card * T.card + a ≤ charge w T T + (a + 1) * T.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T hTS hsize hn
      rcases rule T hTS hn with ⟨G, hG, num, hit⟩ | splitCase
      · exact rigid_charge w hn hG num hit
      · obtain ⟨A, B, D, hT, hA, hB, hd, hAB, hAD, hBD, cross⟩ := splitCase
        subst T
        have hu : Disjoint (A ∪ B) D := Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩
        have cT : ((A ∪ B) ∪ D).card = A.card + B.card + D.card := by
          rw [Finset.card_union_of_disjoint hu, Finset.card_union_of_disjoint hAB]
        have cA := Finset.card_union_of_disjoint hAD
        have cB := Finset.card_union_of_disjoint hBD
        have pa := Finset.card_pos.mpr hA
        have pb := Finset.card_pos.mpr hB
        have inc (E : Finset I) (he : E ⊆ A ∪ B) : E ∪ D ⊆ S := by
          intro i hi
          apply hTS
          rcases Finset.mem_union.mp hi with h | h
          · exact Finset.mem_union_left _ (he h)
          · exact Finset.mem_union_right _ h
        have ia := ih (A ∪ D).card (by omega) (A ∪ D)
          (inc A (by intro i hi; exact Finset.mem_union_left _ hi)) rfl (by
            obtain ⟨i, hi⟩ := hA
            exact ⟨i, Finset.mem_union_left _ hi⟩)
        have ib := ih (B ∪ D).card (by omega) (B ∪ D)
          (inc B (by intro i hi; exact Finset.mem_union_right _ hi)) rfl (by
            obtain ⟨i, hi⟩ := hB
            exact ⟨i, Finset.mem_union_left _ hi⟩)
        have cost : charge w ((A ∪ B) ∪ D) ((A ∪ B) ∪ D) =
            charge w (A ∪ D) (A ∪ D) + charge w (B ∪ D) (B ∪ D) +
            (charge w A B + charge w B A) := by
          simp only [charge_left w hu, charge_right w hu,
            charge_left w hAB, charge_right w hAB, charge_left w hAD,
            charge_right w hAD, charge_left w hBD, charge_right w hBD,
            thin_charge w diag hd] <;> omega
        have between := cross_charge w A B cross
        rw [cA] at ia
        rw [cB] at ib
        rw [cost, cT]
        rcases (show D.card = 0 ∨ D.card = 1 by omega) with e | e <;>
          rw [e] at ia ib ⊢ <;> nlinarith only [ia, ib, between, Nat.zero_le a]
  by_contra h
  have hn : S.Nonempty := Finset.card_pos.mp (by omega)
  have lower := bound S.card S (by intro i hi; exact hi) rfl hn
  have upper : charge w S S ≤ S.card * g := by
    calc
      charge w S S ≤ ∑ _i ∈ S, g := Finset.sum_le_sum cap
      _ = S.card * g := by simp [nsmul_eq_mul]
  have prod := Nat.mul_le_mul_right S.card (show a + g + 1 ≤ S.card by omega)
  nlinarith only [lower, upper, prod, ha]

end HereditaryGuards
```
