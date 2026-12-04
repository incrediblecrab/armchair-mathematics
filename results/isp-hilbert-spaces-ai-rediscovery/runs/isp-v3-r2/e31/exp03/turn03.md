```lean
open MeasureTheory Polynomial
open scoped BigOperators Polynomial

private theorem core_beta (m n : ℕ) :
    (∫ x in (0:ℝ)..1, x^m * (1-x)^n) =
      (m.factorial : ℝ) * n.factorial / (m+n+1).factorial := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
      Nat.factorial_succ m, Nat.cast_mul, Nat.cast_succ]
    field_simp [Nat.factorial_ne_zero] <;> ring
  | succ n ih =>
    have hu (x : ℝ) (_ : x ∈ Set.uIcc (0:ℝ) 1) :
        HasDerivAt (fun t : ℝ => (1-t)^(n+1)) (-((n:ℝ)+1) * (1-x)^n) x := by
      convert (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow (n+1)) using 1 <;>
        simp [id] <;> ring
    have hv (x : ℝ) (_ : x ∈ Set.uIcc (0:ℝ) 1) :
        HasDerivAt (fun t : ℝ => t^(m+1)) (((m:ℝ)+1) * x^m) x := by
      simpa using hasDerivAt_pow (m+1) x
    have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)
    have hrec : ((m:ℝ)+1) * (∫ x in (0:ℝ)..1, x^m * (1-x)^(n+1)) =
        ((n:ℝ)+1) * (∫ x in (0:ℝ)..1, x^(m+1) * (1-x)^n) := by
      calc
        _ = ∫ x in (0:ℝ)..1, (1-x)^(n+1) * (((m:ℝ)+1) * x^m) := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro x hx
          ring
        _ = -(∫ x in (0:ℝ)..1, (-((n:ℝ)+1) * (1-x)^n) * x^(m+1)) := by
          simpa using hb
        _ = _ := by
          rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro x hx
          ring
    apply mul_left_cancel₀ (by positivity : (m:ℝ)+1 ≠ 0)
    rw [hrec, ih, Nat.factorial_succ m, Nat.factorial_succ n,
      show m+1+n+1 = m+(n+1)+1 by omega]
    push_cast
    ring

private theorem endpoint_at_zero (n : ℕ) :
    (2*(n:ℝ)+1) * (∫ x in (0:ℝ)..1, x^n * (1-x)^n) =
      1 / ((2*n).choose n : ℝ) := by
  have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n = n by omega] at hc
  have hc' : (((2*n).choose n : ℝ) * (n.factorial : ℝ)) * n.factorial =
      ((2*n).factorial : ℝ) := by exact_mod_cast hc
  rw [core_beta, show n+n+1 = 2*n+1 by omega, Nat.factorial_succ]
  have hpos : 0 < (2*n).choose n := Nat.choose_pos (by omega)
  have hc0 : ((2*n).choose n : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast
  field_simp [hc0, Nat.factorial_ne_zero]
  nlinarith [congrArg (fun z : ℝ => (2*(n:ℝ)+1)*z) hc']

theorem endpoint_moment_bound (n k : ℕ) :
    |(2*(n:ℝ)+1) * (∫ x in (0:ℝ)..1, x^k * (x^n * (1-x)^n))| ≤
      1 / ((2*n).choose n : ℝ) := by
  have hnon := intervalIntegral.integral_nonneg (μ := volume) (a := (0:ℝ)) (b := 1)
    (f := fun x : ℝ => x^k * (x^n * (1-x)^n)) zero_le_one
    (fun x hx => mul_nonneg (pow_nonneg hx.1 k)
      (mul_nonneg (pow_nonneg hx.1 n) (pow_nonneg (sub_nonneg.mpr hx.2) n)))
  rw [abs_of_nonneg (mul_nonneg (by positivity) hnon), ← endpoint_at_zero n]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on zero_le_one
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro x hx
  exact mul_le_of_le_one_left
    (mul_nonneg (pow_nonneg hx.1 n) (pow_nonneg (sub_nonneg.mpr hx.2) n))
    (pow_le_one₀ hx.1 hx.2)

#find (shiftedLegendre _).natDegree = _
#find (shiftedLegendre _).coeff _ = _
#find _ = shiftedLegendre _
#find shiftedLegendre _ = _
#check Polynomial.eq_prod_roots_of_splits
#check Polynomial.eq_prod_roots_of_monic_of_splits
#check Polynomial.Splits.exists_eval_eq_zero
#check IsAlgClosed.splits
#check Polynomial.natDegree_eq_card_roots
#check Polynomial.derivative
#check Polynomial.hasDerivAt
```
