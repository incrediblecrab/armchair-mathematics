```lean
inductive LiftOp (V : Type) (t : ℕ) where
  | var (v : V)
  | scalar
  | add (a b : Fin t)
  | mul (a b : Fin t)

noncomputable def LiftOp.positive {k V W : Type} [CommSemiring k] {t : ℕ}
    (o : LiftOp V t) (x : V → W) (h : Fin t → ℕ → MvPolynomial W k)
    (j : ℕ) : MvPolynomial W k :=
  match o with
  | .var v => if j = 1 then X (x v) else 0
  | .scalar => 0
  | .add a b => h a j + h b j
  | .mul a b => ∑ ab ∈ Finset.antidiagonal j, h a ab.1 * h b ab.2

theorem layer_pair_budget (t j a b : ℕ) (hj : 0 < j) (hab : a + b = j) :
    (if a = 0 then 1 else t*a) + (if b = 0 then 1 else t*b) ≤ (t+1)*j := by
  rw [Nat.add_mul, Nat.one_mul]
  by_cases ha : a = 0
  · subst a
    simp_all
    omega
  · by_cases hb : b = 0
    · subst b
      simp_all
      omega
    · simp only [if_neg ha, if_neg hb]
      rw [← Nat.mul_add, hab]
      omega

#check MvPolynomial.homogeneousComponent
#check MvPolynomial.homogeneousComponent_mul
#check MvPolynomial.homogeneousComponent_add
#check MvPolynomial.homogeneousComponent_C
#check MvPolynomial.homogeneousComponent_X
#check MvPolynomial.homogeneousComponent_zero
#check MvPolynomial.sum_homogeneousComponent
#check MvPolynomial.homogeneousComponent_of_mem
#check MvPolynomial.totalDegree_finset_sum
#check MvPolynomial.totalDegree_finsetSum_le
#check MvPolynomial.totalDegree_add
#check MvPolynomial.totalDegree_mul
#check Finset.Nat.mem_antidiagonal
#check Finset.Nat.card_antidiagonal
#check Nat.strongRecOn_beta
```
