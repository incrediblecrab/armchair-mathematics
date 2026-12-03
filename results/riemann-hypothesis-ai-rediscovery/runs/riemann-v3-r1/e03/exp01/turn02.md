```lean
open MeasureTheory Set

theorem block_cpow_deriv {x : ℝ} (hx : 0 < x) (p : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ p) (p * (x : ℂ) ^ (p - 1)) x := by
  have hx' : (x : ℂ) ∈ Complex.slitPlane := by
    left
    simpa using hx
  apply HasDerivAt.comp_ofReal
  first
  | exact (Complex.hasStrictDerivAt_cpow_const hx' p).hasDerivAt
  | exact (Complex.hasStrictDerivAt_cpow_const p hx').hasDerivAt
  | apply HasStrictDerivAt.hasDerivAt; exact?
  | simpa using (hasDerivAt_id (x : ℂ)).cpow_const (c := p) hx'
  | exact?

theorem block_double_integral {f g h : ℝ → ℂ} {a : ℝ}
    (hf : ∀ x ≥ a, HasDerivAt f (g x) x)
    (hg : ∀ x ≥ a, HasDerivAt g (h x) x)
    (hh : ∀ x ≥ a, ContinuousAt h x) :
    f a - 2 * f (a + 1) + f (a + 2) =
      ∫ x in a..a + 1, ∫ y in x..x + 1, h y := by
  have hmem {x y : ℝ} (hy : y ∈ uIcc x (x + 1)) : x ≤ y := by
    rw [uIcc_of_le (by linarith)] at hy
    exact hy.1
  have inner (x : ℝ) (hx : a ≤ x) :
      (∫ y in x..x + 1, h y) = g (x + 1) - g x := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · exact fun y hy => hg y (hx.trans (hmem hy))
    · apply ContinuousOn.intervalIntegrable
      exact fun y hy => (hh y (hx.trans (hmem hy))).continuousWithinAt
  have hd (x : ℝ) (hx : a ≤ x) :
      HasDerivAt (fun t => f (t + 1) - f t) (g (x + 1) - g x) x := by
    apply HasDerivAt.sub _ (hf x hx)
    simpa [Function.comp_def] using
      (hf (x + 1) (by linarith)).comp x ((hasDerivAt_id x).add_const 1)
  have hc : ContinuousOn (fun x => g (x + 1) - g x) (uIcc a (a + 1)) := by
    intro x hx
    have H := hmem hx
    apply ContinuousAt.continuousWithinAt
    exact ((hg (x + 1) (by linarith)).continuousAt.comp
      (continuousAt_id.add continuousAt_const)).sub (hg x H).continuousAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hd x (hmem hx)) hc.intervalIntegrable
  rw [intervalIntegral.integral_congr (fun x hx => inner x (hmem hx)), he]
  rw [show a + 1 + 1 = a + 2 by ring]
  ring

#check intervalIntegral.norm_integral_le_of_norm_le_const
#check exists_deriv_eq_slope
#check exists_hasDerivAt_eq_slope
#check Summable.of_norm_bounded
#check Real.tsum_le_of_sum_range_le
#check ZMod.LFunction_eq_LSeries
#check riemannZeta_eq_tsum_one_div_nat_cpow
#check Complex.cpow_neg
```
