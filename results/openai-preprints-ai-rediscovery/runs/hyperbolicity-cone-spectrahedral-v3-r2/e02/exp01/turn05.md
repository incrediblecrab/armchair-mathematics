```lean
-- If a linear functional kills every slice of a polynomial Gram kernel,
-- it kills each feature. This lets us test divisibility of the features
-- by applying coefficient functionals to polynomial remainders.
theorem vamos_gram_annihilator {ι : Type} [Fintype ι]
    (g : ι → Polynomial ℝ) (L : Polynomial ℝ →ₗ[ℝ] ℝ)
    (h : ∀ s : ℝ, L (∑ i, (g i).eval s • g i) = 0) :
    ∀ i, L (g i) = 0 := by
  classical
  have hp : (∑ i, L (g i) • g i) = (0 : Polynomial ℝ) := by
    apply Polynomial.funext
    intro x
    simpa [Polynomial.eval_finset_sum, smul_eq_mul, mul_comm] using h x
  have hs := congrArg L hp
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hs
  intro i
  have hle : L (g i) * L (g i) ≤ ∑ j, L (g j) * L (g j) :=
    Finset.single_le_sum (f := fun j => L (g j) * L (g j))
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [hs] at hle
  nlinarith [sq_nonneg (L (g i))]

#check Polynomial.modByMonicHom
#check Polynomial.modByMonic_eq_zero_iff_dvd
#check Polynomial.lcoeff
```
