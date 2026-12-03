```lean
noncomputable def plugBits {V : Type} {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) (ZMod 2) →ₐ[ZMod 2] MvPolynomial V (ZMod 2) :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

theorem plugBits_monomial_trueOnSupport {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) (e : Fin r → Bool)
    (h : ∀ i, d (.inr i) ≠ 0 → e i = true) :
    plugBits e (monomial d c) = plugBits (fun _ => true) (monomial d c) := by
  classical
  unfold plugBits
  rw [aeval_monomial, aeval_monomial]
  congr 1
  apply Finset.prod_congr rfl
  rintro (v | i) hi
  · rfl
  · simp [h i (Finsupp.mem_support_iff.mp hi)]

theorem plugBits_monomial_falseAt {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) (e : Fin r → Bool)
    (i : Fin r) (hi : d (.inr i) ≠ 0) (he : e i = false) :
    plugBits e (monomial d c) = 0 := by
  classical
  unfold plugBits
  rw [aeval_monomial]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
  simp [he, hi]

#check Finset.sum_involution
#check Finset.sum_ninvolution
#check Finset.sum_eq_single
#check MvPolynomial.totalDegree
#check MvPolynomial.le_totalDegree
#check MvPolynomial.as_sum
#check MvPolynomial.sum_def
#check Finsupp.card_support_le_sum
#check Finset.card_le_sum
#check CharTwo.add_self_eq_zero
```
