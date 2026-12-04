```lean
open scoped BigOperators
open NormedSpace

#find HasSum (fun n : ℕ => _ ^ n / (n.factorial : ℝ)) _
#find HasSum _ (Real.exp _)
#check Summable.tsum_prod
#check summable_prod_of_nonneg
#check Complex.Gamma_eq_integral

theorem poissonNewton_partial_kernel (u : ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range K, u * (1 - u)^k) = 1 - (1 - u)^K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem poissonNewton_scalar (x u : ℝ) :
    HasSum (fun K : ℕ =>
      (Real.exp (-x) * x^K / (K.factorial : ℝ)) * (1 - (1 - u)^K))
      (1 - Real.exp (-x * u)) := by
  have hex (t : ℝ) :
      HasSum (fun K : ℕ => t^K / (K.factorial : ℝ)) (Real.exp t) := by
    first
    | exact expSeries_div_hasSum_exp t
    | simpa only [Real.exp_eq_exp_ℝ] using expSeries_div_hasSum_exp t
    | simpa only [Real.exp_eq_exp_ℝ] using expSeries_div_hasSum_exp ℝ t
    | simpa only [Real.exp_eq_exp_ℝ, div_eq_mul_inv, mul_comm] using
        expSeries_hasSum_exp ℝ t
    | exact Real.hasSum_pow_div_factorial_of_mem_ball (by simp)
  have he : Real.exp (-x) * (Real.exp x - Real.exp (x * (1 - u))) =
      1 - Real.exp (-x * u) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      show -x + x * (1 - u) = -x * u by ring]
  rw [← he]
  convert ((hex x).sub (hex (x * (1 - u)))).mul_left (Real.exp (-x)) using 1
  funext K
  simp only [Pi.sub_apply, mul_pow]
  ring

theorem poissonNewton_finite {ι : Type*} (T : Finset ι) (a u : ι → ℝ) (x : ℝ) :
    HasSum (fun K : ℕ =>
      (Real.exp (-x) * x^K / (K.factorial : ℝ)) *
        (∑ k ∈ Finset.range K, ∑ i ∈ T, a i * (u i * (1 - u i)^k)))
      (∑ i ∈ T, a i * (1 - Real.exp (-x * u i))) := by
  classical
  have h : HasSum (fun K : ℕ => ∑ i ∈ T, a i *
      ((Real.exp (-x) * x^K / (K.factorial : ℝ)) * (1 - (1 - u i)^K)))
      (∑ i ∈ T, a i * (1 - Real.exp (-x * u i))) :=
    hasSum_sum (fun i _ => (poissonNewton_scalar x (u i)).mul_left (a i))
  convert h using 1
  funext K
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum, poissonNewton_partial_kernel]
  ring
```
