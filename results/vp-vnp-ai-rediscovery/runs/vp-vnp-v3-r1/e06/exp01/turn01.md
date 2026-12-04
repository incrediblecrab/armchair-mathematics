```lean
def BalancedGate (s d : ℕ) (w : ℕ → ℕ) (i : ℕ) : Prop :=
  i < s ∧ d ≤ 3 * w i ∧ 3 * w i ≤ 2 * d

def LabelledSteps {A : Type*} [CommSemiring A] (s : ℕ)
    (p : ℕ → A) (w : ℕ → ℕ) : Prop :=
  ∀ k < s, w k ≤ 1 ∨
    (∃ i < k, ∃ j < k, w i = w k ∧ w j = w k ∧ p k = p i + p j) ∨
    (∃ i < k, ∃ j < k, w k = w i + w j ∧ p k = p i * p j)

theorem balanced_frontier {A : Type*} [CommSemiring A]
    {s d : ℕ} (hd : 2 ≤ d) {p : ℕ → A} {w : ℕ → ℕ}
    (steps : LabelledSteps s p w) :
    ∀ k < s, d ≤ 3 * w k →
      p k ∈ Ideal.span (p '' {i | BalancedGate s d w i}) := by
  let I := Ideal.span (p '' {i | BalancedGate s d w i})
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hw
    change p k ∈ I
    by_cases hm : 3 * w k ≤ 2 * d
    · exact Ideal.subset_span ⟨k, ⟨hk, hw, hm⟩, rfl⟩
    rcases steps k hk with hsmall | ⟨i, hi, j, hj, hwi, hwj, he⟩ |
      ⟨i, hi, j, hj, hwij, he⟩
    · omega
    · rw [he]
      exact I.add_mem (ih i hi (by omega) (by omega)) (ih j hj (by omega) (by omega))
    · rw [he]
      by_cases h : d ≤ 3 * w j
      · exact I.mul_mem_left _ (ih j hj (by omega) h)
      · rw [mul_comm]
        exact I.mul_mem_left _ (ih i hi (by omega) (by omega))

#check MvPolynomial.IsHomogeneous
#check MvPolynomial.IsHomogeneous.add
#check MvPolynomial.IsHomogeneous.mul
#check MvPolynomial.isHomogeneous_zero
#check MvPolynomial.isHomogeneous_one
#check MvPolynomial.IsHomogeneous.eq_sum
#check MvPolynomial.eval_monomial
#check MvPolynomial.homogeneousComponent
#check Finsupp.sum_eq_single
#check Finsupp.eq_single_iff
#check Matrix.rank_mul_le_left
#check Matrix.rank_le_card_cols
#check Matrix.rank_one
#check Fintype.sum_sum_type
#check MvPolynomial.as_sum
#check MvPolynomial.isHomogeneous_iff_totalDegree
```
