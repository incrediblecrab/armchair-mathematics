```lean
#find analyticOrderAt _ _ = 1
#find analyticOrderAt _ _ = 1 ↔ _
#find analyticOrderAt _ _ = ((_ : ℕ) : ℕ∞) ↔ _
#find _ ↔ analyticOrderAt _ _ = ((_ : ℕ) : ℕ∞)
#find analyticOrderAt (deriv _) _ = _
#find AnalyticAt ℂ (dslope _ _) _
#find AnalyticAt ℂ riemannZeta _
#find DifferentiableOn ℂ riemannZeta _
#check differentiableAt_riemannZeta
#check DifferentiableOn.analyticAt
#check dslope_same
#check sub_smul_dslope
#check finsum_of_infinite_support
#check finsum_mem_def
#find (∑ᶠ i ∈ _, _) = ∑ᶠ i, _

theorem moment_count_linear_bound {a b n s x q : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn : 0 ≤ n) (hs : 0 ≤ s) (hfirst : a * n ≤ x)
    (hsecond : q ≤ b * n) (hcs : x ^ 2 ≤ s * q) :
    a ^ 2 / b * n ≤ s := by
  rcases hn.eq_or_lt with rfl | hn'
  · simpa using hs
  have hh : (a * n) ^ 2 ≤ s * (b * n) :=
    (pow_le_pow_left₀ (mul_nonneg ha.le hn) hfirst 2).trans
      (hcs.trans (mul_le_mul_of_nonneg_left hsecond hs))
  have hh' : (a ^ 2 * n) * n ≤ (s * b) * n := by
    nlinarith only [hh]
  rw [div_mul_eq_mul_div, div_le_iff₀ hb]
  exact le_of_mul_le_mul_right hh' hn'

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)
```
