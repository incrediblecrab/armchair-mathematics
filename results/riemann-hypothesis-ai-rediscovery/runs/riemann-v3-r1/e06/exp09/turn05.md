```lean
open MeasureTheory
open scoped ENNReal ComplexConjugate BigOperators
open InnerProductSpace

#check lp
#check Memℓp
#check memℓp_gen
#check Memℓp.toLp
#check lp.inner_eq_tsum
#check lp.coeFn_add
#check lp.coeFn_smul
#check lp.coeFn_toLp
#check inner_self_eq_norm_sq_to_K
#check Complex.hasSum_geometric_of_norm_lt_one
#check hasSum_geometric_of_norm_lt_one
#check Complex.sq_norm
#check Complex.normSq_apply
#check Complex.mul_conj
#check norm_sub_sq
#check norm_inner_le_norm
#check summable_geometric_of_lt_one

example (z : ℂ) (hz : ‖z‖ < 1) :
    Memℓp (fun n : ℕ => conj z ^ n) 2 := by
  first
  | apply (memℓp_gen (by norm_num) (by norm_num)).2
    simpa [norm_pow, ← pow_mul, Nat.mul_comm] using
      summable_geometric_of_lt_one (sq_nonneg ‖z‖) (by nlinarith [norm_nonneg z] : ‖z‖^2 < 1)
  | exact?
```
