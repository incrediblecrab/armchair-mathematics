```lean
open MeasureTheory Polynomial
open scoped BigOperators Polynomial

private theorem core_test {f : ℝ → ℂ} (hf : Continuous f) {m : ℕ}
    (h : ∀ k ≤ m, (∫ t in (0 : ℝ)..1, (t : ℂ)^k * f t) = 0)
    (r : ℂ[X]) (hr : r.natDegree ≤ m) :
    (∫ t in (0 : ℝ)..1, r.eval (t : ℂ) * f t) = 0 := by
  classical
  have he (t : ℝ) : r.eval (t : ℂ) * f t =
      ∑ i ∈ Finset.range (r.natDegree + 1), r.coeff i * ((t : ℂ)^i * f t) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    simp_rw [mul_assoc]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [intervalIntegral.integral_const_mul, h k (by omega), mul_zero]
  · intro i hi
    apply Continuous.intervalIntegrable
    fun_prop

private theorem core_nonroot (p : ℂ[X]) (hp : p ≠ 0) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, p.eval (t : ℂ) ≠ 0 := by
  by_contra! h
  have hs : Complex.ofReal '' Set.Ioo (0 : ℝ) 1 ⊆ {z : ℂ | p.IsRoot z} := by
    rintro _ ⟨t, ht, rfl⟩
    exact h t ht
  have hfin : {z : ℂ | p.IsRoot z}.Finite := by exact?
  exact ((Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).image
    Complex.ofReal_injective.injOn) (hfin.subset hs)

#check intervalIntegral.integral_pos_of_continuousOn_of_nonneg_nonzero
#check intervalIntegral.integral_ofReal
#check integral_ofReal
#check Complex.mul_conj
#check Complex.sq_norm
#check Polynomial.eval_map
#check Polynomial.eval_map_apply
#check Polynomial.eval₂_at_apply
#check Polynomial.natDegree_map_le
#check Polynomial.natDegree_mul_le
#check Complex.betaIntegral
#check integral_pow_mul_one_sub_pow
```
