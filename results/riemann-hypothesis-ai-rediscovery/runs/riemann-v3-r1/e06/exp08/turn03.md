```lean
open scoped BigOperators ComplexConjugate
open Complex Metric Set

theorem cluster_hankel_expand {ι : Type*} [Fintype ι] (u : ι → ℂ)
    (N : ℕ) (v : ℕ → ℂ) :
    (∑ i, (∑ j ∈ Finset.range N, v j * u i ^ j) ^ 2) =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        v j * v k * ∑ i, u i ^ (j + k) := by
  classical
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range N)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range N)]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add]
  ring

theorem cluster_negative_moment_refutes {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (hz : ∀ i, riemannZeta (z i) = 0)
    (hnt : ∀ i, ¬ ∃ n : ℕ, z i = -2 * ((n : ℂ) + 1))
    (h1 : ∀ i, z i ≠ 1) {c : ℂ} (hc : c.re = 1 / 2)
    (t : ℝ) (S : ℕ → ℂ) (N : ℕ) (v : ℕ → ℝ)
    (hS : ∀ j < N, ∀ k < N, S (j + k) =
      ∑ i, ((z i - c) * (-Complex.I) * (t : ℂ)) ^ (j + k))
    (hneg : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      (v j : ℂ) * (v k : ℂ) * S (j + k)).re < 0) : ¬ P := by
  classical
  intro hP
  let x (i : ι) : ℝ := ((z i).im - c.im) * t
  have hnode (i : ι) : (z i - c) * (-Complex.I) * (t : ℂ) = (x i : ℂ) := by
    apply Complex.ext <;>
      simp [x, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        hP (z i) (hz i) (hnt i) (h1 i), hc] <;> ring
  have hid : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      (v j : ℂ) * (v k : ℂ) * S (j + k)) =
      (↑(∑ i, (∑ j ∈ Finset.range N, v j * x i ^ j) ^ 2) : ℂ) := by
    push_cast
    rw [cluster_hankel_expand]
    refine Finset.sum_congr rfl fun j hj => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hS j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)]
    simp_rw [hnode]
  rw [hid, Complex.ofReal_re] at hneg
  exact (not_lt_of_ge (Finset.sum_nonneg (fun i _ => sq_nonneg _))) hneg

theorem cluster_product_deriv {ι : Type*} (T : Finset ι) (a : ι → ℂ) (w : ℂ)
    (ha : ∀ i ∈ T, w ≠ a i) :
    HasDerivAt (fun z : ℂ => ∏ i ∈ T, (z - a i))
      ((∏ i ∈ T, (w - a i)) * ∑ i ∈ T, (w - a i)⁻¹) w := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const w (1 : ℂ))
  | @insert i T hi ih =>
    have hn := sub_ne_zero.mpr (ha i (Finset.mem_insert_self _ _))
    have h := ((hasDerivAt_id w).sub_const (a i)).mul
      (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)))
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    convert h using 1 <;> simp only [id_eq, one_mul] <;> field_simp [hn] <;> ring

#check circleIntegral
#check CircleIntegrable
#check circleIntegral.integral_congr
#check circleIntegral.integral_add
#check circleIntegral.integral_sum
#check circleIntegral.integral_const_mul
#check ContinuousOn.circleIntegrable
#check Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
#check Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
#check Complex.circleIntegral_sub_inv_smul_of_differentiable_on
#check AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff
#check AnalyticAt.exists_eventuallyEq_pow_smul_nonzero
#check MeromorphicOn.extractZerosPoles
```
