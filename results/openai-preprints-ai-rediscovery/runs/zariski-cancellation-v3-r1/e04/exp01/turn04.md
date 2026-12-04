```lean
open MvPolynomial

private theorem rf_aeval_pd {ι : Type} (i : ι) (u : MvPolynomial ι ℂ)
    (f : Polynomial ℂ) :
    pderiv i (Polynomial.aeval u f) =
      Polynomial.aeval u (Polynomial.derivative f) * pderiv i u := by
  have hC (c : ℂ) : Polynomial.aeval u (Polynomial.C c) = C c :=
    Polynomial.aeval_C u c
  have step (p : Polynomial ℂ)
      (hp : pderiv i (Polynomial.aeval u p) =
        Polynomial.aeval u (Polynomial.derivative p) * pderiv i u) :
      pderiv i (Polynomial.aeval u (p * Polynomial.X)) =
        Polynomial.aeval u (Polynomial.derivative (p * Polynomial.X)) * pderiv i u := by
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, Polynomial.aeval_X,
      Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, map_add]
    ring
  induction f using Polynomial.induction_on with
  | C c => simp [hC]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n a ih =>
    simpa only [pow_succ, ← mul_assoc] using step _ ih

private theorem rf_eval_aeval {ι : Type} (x : ι → ℂ) (u : MvPolynomial ι ℂ)
    (f : Polynomial ℂ) :
    eval x (Polynomial.aeval u f) = f.eval (eval x u) := by
  exact (Polynomial.aeval_algHom_apply (MvPolynomial.aeval x) u f).symm

private theorem rf_aeval_degree {ι : Type} (u : MvPolynomial ι ℂ)
    (hu : u.totalDegree ≤ 1) (f : Polynomial ℂ) :
    (Polynomial.aeval u f).totalDegree ≤ f.natDegree := by
  classical
  have hC (c : ℂ) : Polynomial.aeval u (Polynomial.C c) = C c :=
    Polynomial.aeval_C u c
  have he := congrArg (Polynomial.aeval u) f.as_sum_support_C_mul_X_pow
  simp only [map_sum, map_mul, map_pow, hC, Polynomial.aeval_X] at he
  rw [he]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro i hi
  calc
    _ ≤ (C (f.coeff i) : MvPolynomial ι ℂ).totalDegree + (u ^ i).totalDegree :=
      totalDegree_mul _ _
    _ ≤ i * u.totalDegree := by
      simpa only [totalDegree_C, zero_add] using totalDegree_pow u i
    _ ≤ i * 1 := Nat.mul_le_mul_left i hu
    _ ≤ f.natDegree := by
      rw [Nat.mul_one]
      exact Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)

private theorem rf_lin_degree {ι : Type} [Fintype ι] (l : ι → ℂ) :
    (∑ i, C (l i) * X i : MvPolynomial ι ℂ).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro i _
  exact (totalDegree_mul _ _).trans (by simp)

private theorem rf_scalar_root (g : Polynomial ℂ) (hg : 2 ≤ g.natDegree) (m c : ℂ) :
    ∃ t : ℂ, g.eval t + m * t = c := by
  let a : Polynomial ℂ := Polynomial.C m * Polynomial.X - Polynomial.C c
  have ha : a.natDegree ≤ 1 := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · exact Polynomial.natDegree_mul_le.trans (by simp)
    · simp
  have hd : (g + a).natDegree = g.natDegree :=
    Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (g + a) (by
    intro he
    have hz : (g + a).natDegree = 0 := by simp [Polynomial.natDegree, he]
    omega)
  change (g + (Polynomial.C m * Polynomial.X - Polynomial.C c)).eval t = 0 at ht
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] at ht
  exact ⟨t, by linear_combination ht⟩
```
