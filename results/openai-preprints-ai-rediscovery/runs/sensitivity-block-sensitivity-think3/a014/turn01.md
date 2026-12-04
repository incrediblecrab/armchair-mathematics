```lean
namespace GuardSeparatorCount

variable {R : Type} [DecidableEq R]

/-- Outside at most `a` exceptional target rows, every other row supplies a guard. -/
def Rigid (G : R → R → ℕ) (a : ℕ) (S : Finset R) : Prop :=
  ∃ H ⊆ S, H.card ≤ a ∧
    ∀ j ∈ S, j ∉ H → ∀ i ∈ S, i ≠ j → 1 ≤ G i j

/-- After removing at most one row, every cross-pair has at least two guards. -/
def Splits (G : R → R → ℕ) (S : Finset R) : Prop :=
  ∃ A B C : Finset R, A ∪ B ∪ C = S ∧
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    C.card ≤ 1 ∧ ∀ i ∈ A, ∀ j ∈ B, 2 ≤ G i j + G j i

private def debt (G : R → R → ℕ) (i j : R) : ℤ :=
  if i = j then 0 else 1 - (G i j : ℤ)

private def rect (G : R → R → ℕ) (S T : Finset R) : ℤ :=
  ∑ i ∈ S, ∑ j ∈ T, debt G i j

private theorem line_formula (S : Finset R) {p : R} (hp : p ∈ S) (w : R → ℕ) :
    (∑ i ∈ S, if i = p then (0 : ℤ) else 1 - (w i : ℤ)) =
      (S.card : ℤ) - 1 - ∑ i ∈ S.erase p, (w i : ℤ) := by
  have hn : 0 < S.card := Finset.card_pos.mpr ⟨p, hp⟩
  have he := Finset.card_erase_of_mem hp
  have hc : ((S.erase p).card : ℤ) = (S.card : ℤ) - 1 := by omega
  calc
    _ = (∑ i ∈ S.erase p, if i = p then (0 : ℤ) else 1 - (w i : ℤ)) +
          (if p = p then (0 : ℤ) else 1 - (w p : ℤ)) :=
      (Finset.sum_erase_add S _ hp).symm
    _ = ∑ i ∈ S.erase p, ((1 : ℤ) - (w i : ℤ)) := by
      rw [if_pos rfl, add_zero]
      exact Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hc]

private theorem rigid_debt (G : R → R → ℕ) (a : ℕ) (S : Finset R)
    (hn : S.Nonempty) (hr : Rigid G a S) :
    rect G S S ≤ (a : ℤ) * ((S.card : ℤ) - 1) := by
  obtain ⟨H, hHS, hsize, hall⟩ := hr
  have hp := Finset.card_pos.mpr hn
  have col (j : R) (hj : j ∈ S) :
      (∑ i ∈ S, debt G i j) ≤ if j ∈ H then (S.card : ℤ) - 1 else 0 := by
    by_cases h : j ∈ H
    · rw [if_pos h]
      unfold debt
      rw [line_formula S hj (fun i => G i j)]
      exact sub_le_self _ (Finset.sum_nonneg fun _ _ => by positivity)
    · rw [if_neg h]
      apply Finset.sum_nonpos
      intro i hi
      by_cases e : i = j
      · simp [debt, e]
      · have hb := hall j hj h i hi e
        simp only [debt, if_neg e]
        omega
  have hfilter : (S.filter fun j => j ∈ H) = H := by
    ext j
    exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hHS h, h⟩⟩
  unfold rect
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ S, (if j ∈ H then (S.card : ℤ) - 1 else 0) :=
      Finset.sum_le_sum col
    _ = (H.card : ℤ) * ((S.card : ℤ) - 1) := by
      rw [← Finset.sum_filter, hfilter]
      simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by omega)

private theorem left_add (G : R → R → ℕ) {A B : Finset R}
    (h : Disjoint A B) (T : Finset R) :
    rect G (A ∪ B) T = rect G A T + rect G B T := by
  simp only [rect, Finset.sum_union h]

private theorem right_add (G : R → R → ℕ) {A B : Finset R}
    (h : Disjoint A B) (T : Finset R) :
    rect G T (A ∪ B) = rect G T A + rect G T B := by
  simp only [rect, Finset.sum_union h, Finset.sum_add_distrib]

private theorem split_debt (G : R → R → ℕ) (A B C : Finset R)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hc : C.card ≤ 1) (cross : ∀ i ∈ A, ∀ j ∈ B, 2 ≤ G i j + G j i) :
    rect G (A ∪ B ∪ C) (A ∪ B ∪ C) ≤
      rect G (A ∪ C) (A ∪ C) + rect G (B ∪ C) (B ∪ C) := by
  have habc : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hac, hbc⟩
  have zero : rect G C C = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have e : i = j := Finset.card_le_one.mp hc i hi j hj
    simp [debt, e]
  have hx : rect G A B + rect G B A ≤ 0 := by
    unfold rect
    have swap : (∑ j ∈ B, ∑ i ∈ A, debt G j i) =
        ∑ i ∈ A, ∑ j ∈ B, debt G j i := by rw [Finset.sum_comm]
    rw [swap, ← Finset.sum_add_distrib]
    apply Finset.sum_nonpos
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_nonpos
    intro j hj
    have ne : i ≠ j := by
      rintro rfl
      exact Finset.disjoint_left.mp hab hi hj
    have h := cross i hi j hj
    simp only [debt, if_neg ne, if_neg ne.symm]
    omega
  simp only [left_add G habc, left_add G hab, left_add G hac, left_add G hbc,
    right_add G habc, right_add G hab, right_add G hac, right_add G hbc, zero]
  linarith only [hx]

private theorem hereditary_debt (G : R → R → ℕ) (a : ℕ) (F : Finset R)
    (hn : F.Nonempty)
    (resolve : ∀ S ⊆ F, S.Nonempty → Rigid G a S ∨ Splits G S) :
    rect G F F ≤ (a : ℤ) * ((F.card : ℤ) - 1) := by
  have aux : ∀ k : ℕ, ∀ S : Finset R, S.card = k → S ⊆ F → S.Nonempty →
      rect G S S ≤ (a : ℤ) * ((S.card : ℤ) - 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hk hSF hS
      rcases resolve S hSF hS with hr | hs
      · exact rigid_debt G a S hS hr
      obtain ⟨A, B, C, e, na, nb, hab, hac, hbc, hc, cross⟩ := hs
      subst S
      have habc : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hac, hbc⟩
      have cA := Finset.card_union_of_disjoint hac
      have cB := Finset.card_union_of_disjoint hbc
      have cAB := Finset.card_union_of_disjoint hab
      have cAll := Finset.card_union_of_disjoint habc
      have pa := Finset.card_pos.mpr na
      have pb := Finset.card_pos.mpr nb
      have subA : A ∪ C ⊆ A ∪ B ∪ C := by
        intro i hi
        simp only [Finset.mem_union] at hi ⊢
        tauto
      have subB : B ∪ C ⊆ A ∪ B ∪ C := by
        intro i hi
        simp only [Finset.mem_union] at hi ⊢
        tauto
      have bA := ih (A ∪ C).card (by omega) (A ∪ C) rfl
        (subA.trans hSF) (Finset.card_pos.mp (by omega))
      have bB := ih (B ∪ C).card (by omega) (B ∪ C) rfl
        (subB.trans hSF) (Finset.card_pos.mp (by omega))
      have sizes :
          (((A ∪ C).card : ℤ) - 1) + (((B ∪ C).card : ℤ) - 1) ≤
            ((A ∪ B ∪ C).card : ℤ) - 1 := by omega
      calc
        _ ≤ _ := split_debt G A B C hab hac hbc hc cross
        _ ≤ _ := add_le_add bA bB
        _ ≤ _ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left sizes (by positivity)
  exact aux _ F rfl Finset.Subset.rfl hn

/-- A hereditary separator-or-rigidity alternative converts endpoint guard
capacity `g` and rejecting addition capacity `a` into a bound on the pack. -/
theorem separator_guard_bound (G : R → R → ℕ) (F : Finset R) (a g : ℕ)
    (ha : 0 < a) (capacity : ∀ i ∈ F, ∑ j ∈ F.erase i, G i j ≤ g)
    (resolve : ∀ S ⊆ F, S.Nonempty → Rigid G a S ∨ Splits G S) :
    F.card ≤ a + g := by
  by_contra! bad
  have hp : 0 < F.card := by omega
  have upper := hereditary_debt G a F (Finset.card_pos.mp hp) resolve
  have row (i : R) (hi : i ∈ F) :
      (F.card : ℤ) - 1 - g ≤ ∑ j ∈ F, debt G i j := by
    have cap : (∑ j ∈ F.erase i, (G i j : ℤ)) ≤ (g : ℤ) := by
      exact_mod_cast capacity i hi
    calc
      _ ≤ (F.card : ℤ) - 1 - ∑ j ∈ F.erase i, (G i j : ℤ) := by omega
      _ = ∑ j ∈ F, if j = i then (0 : ℤ) else 1 - (G i j : ℤ) :=
        (line_formula F hi (G i)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases e : i = j
        · subst j; simp [debt]
        · simp [debt, e, e.symm]
  have lower : (F.card : ℤ) * ((F.card : ℤ) - 1 - g) ≤ rect G F F := by
    calc
      _ = ∑ _i ∈ F, ((F.card : ℤ) - 1 - g) := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum row
  have hm := mul_le_mul_of_nonneg_right
    (show (g : ℤ) + 1 ≤ (F.card : ℤ) - a by omega)
    (show (0 : ℤ) ≤ (F.card : ℤ) - 1 by omega)
  have hg : (g : ℤ) + 1 ≤ (F.card : ℤ) - 1 := by omega
  nlinarith only [lower, upper, hm, hg]

end GuardSeparatorCount
```
