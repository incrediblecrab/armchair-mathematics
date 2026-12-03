```lean
theorem vamos_gram_annihilator {σ ι : Type} [Fintype ι]
    (g : ι → MvPolynomial σ ℝ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (h : ∀ x : σ → ℝ, L (∑ i, MvPolynomial.eval x (g i) • g i) = 0) :
    ∀ i, L (g i) = 0 := by
  classical
  have hp : (∑ i, L (g i) • g i) = (0 : MvPolynomial σ ℝ) := by
    apply MvPolynomial.funext
    intro x
    simpa [map_sum, MvPolynomial.smul_eq_C_mul, mul_comm] using h x
  have hs := congrArg L hp
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hs
  intro i
  have hle : L (g i) * L (g i) ≤ ∑ j, L (g j) * L (g j) :=
    Finset.single_le_sum (f := fun j => L (g j) * L (g j))
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  rw [hs] at hle
  nlinarith [sq_nonneg (L (g i))]

#check Submodule.exists_le_ker_of_notMem
#check Submodule.exists_le_ker_of_not_mem
#check SeparatingDual.exists_ne_zero
#check Submodule.mkQ
#check Ideal.mem_span_singleton
#check MvPolynomial.eval_smul
```
