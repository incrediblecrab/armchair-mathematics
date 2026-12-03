```lean
noncomputable section

-- For a folded chart with probability element 2 dp dq, each of the
-- three chord tests has this same integral, by permuting the simplex.
theorem edgeMoment_pair_price :
    2 * (∫ p : ℝ in 0..1, ∫ q : ℝ in 0..(1-p), p^2*q^2) = 1/90 := by
  calc
    _ = ∫ p : ℝ in 0..1,
        (-2/3)*p^5 + 2*p^4 + (-2)*p^3 + (2/3)*p^2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro p _
      dsimp only
      rw [intervalIntegral.integral_const_mul (p^2) (fun q : ℝ => q^2), integral_pow]
      ring
    _ = _ := by
      simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
        [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow]
      norm_num

-- For 0 ≤ ε ≤ 1/2 the integral subtracted here is the probability
-- of the complement of the clipping strip {min p q ≤ ε}.
theorem edgeMoment_strip_price (ε : ℝ) :
    1 - 2*(∫ p : ℝ in ε..(1-ε), (1-p)-ε) = 4*ε-4*ε^2 := by
  rw [show (fun p : ℝ => (1-p)-ε) = (fun p : ℝ => (1-ε)-p^1) by
    funext p; ring]
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((continuous_pow 1).intervalIntegrable _ _), intervalIntegral.integral_const, integral_pow]
  simp only [smul_eq_mul]
  ring

private theorem edgeMoment_inverse_jacobian {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/1000) :
    (Real.sqrt (1+r))⁻¹ ≤ 1 - (499/1000)*r := by
  let k := 1 - (499/1000)*r
  have hk : 0 ≤ k := by dsimp [k]; linarith only [hs]
  have hd : 0 < Real.sqrt (1+r) := by positivity
  have hpoly : 1 ≤ (1+r)*k^2 := by
    dsimp [k]
    nlinarith only [hr, mul_nonneg hr (sub_nonneg.mpr hs), mul_nonneg hr (sq_nonneg r)]
  have he : (k*Real.sqrt (1+r))^2 = (1+r)*k^2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith only [hr])]
    ring
  rw [← one_div, div_le_iff₀ hd]
  change 1 ≤ k * Real.sqrt (1+r)
  by_contra! hlt
  have hpos : 0 < 1 + k*Real.sqrt (1+r) := by linarith only [mul_nonneg hk hd.le]
  nlinarith only [mul_pos (sub_pos.mpr hlt) hpos, he, hpoly]

theorem edgeMoment_base_price_nonneg {F E V : ℝ}
    (hF : F ≤ 7/64) (hE : 0 ≤ E) (hV : V ≤ 1/2) :
    0 ≤ 1 - 8*F + 8*(1/4032 : ℝ)^2*(E-V) := by
  linarith only [hF,hE,hV]

-- Both s↔u and s↔v moves have squared physical tilt 3 ε²/4;
-- the u↔v move has squared physical tilt ε². Their weights are 1,1,5.
-- Subtract their untilted prices before charging the tilted prices.
theorem edgeMoment_strict_fractional_budget :
    let ε : ℝ := 1/4032
    1 + 8*ε^2*(28*ε-1/720) +
      (8/360)*(2*((Real.sqrt (1+3*ε^2/4))⁻¹-1) +
               5*((Real.sqrt (1+ε^2))⁻¹-1)) ≤ 1-1/600000000 := by
  dsimp only
  have h₁ := edgeMoment_inverse_jacobian (r := 3*(1/4032 : ℝ)^2/4)
    (by norm_num) (by norm_num)
  have h₂ := edgeMoment_inverse_jacobian (r := (1/4032 : ℝ)^2)
    (by norm_num) (by norm_num)
  ring_nf at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end
```
