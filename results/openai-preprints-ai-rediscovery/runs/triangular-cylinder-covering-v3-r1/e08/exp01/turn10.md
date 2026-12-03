```lean
theorem corner_triangle_weight_removal
    (w : ℝ → ℝ)
    (hi : IntervalIntegrable w volume 0 1)
    (hit : IntervalIntegrable (fun t : ℝ => t*w t) volume 0 1)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t ∧ w t ≤ 1-t) :
    let M := ∫ t : ℝ in 0..1, w t
    M^2/2 + M^3/6 ≤ ∫ t : ℝ in 0..1, t*w t := by
  intro M
  have hM : 0 ≤ M :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t ht => (hw t ht).1)
  have hM' : M ≤ 1 := by
    have H := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      hi (continuous_const.intervalIntegrable 0 1 (μ := volume))
      (g := fun _ : ℝ => (1 : ℝ)) (fun t ht => (hw t ht).2.trans (by linarith [ht.1]))
    simpa [M] using H
  let F (t : ℝ) := max (M-t) 0 * (1-t)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hpoly :
      (∫ t : ℝ in 0..M, (M-t)*(1-t)) = M^2/2-M^3/6 := by
    calc
      _ = ∫ t : ℝ in 0..M, M + (-(M+1))*t^1 + t^2 := by
        apply intervalIntegral.integral_congr
        intro t ht
        ring
      _ = _ := by
        simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
          [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
           intervalIntegral.integral_const, integral_pow, smul_eq_mul]
        norm_num <;> ring
  have hprice : (∫ t : ℝ in 0..1, F t) = M^2/2-M^3/6 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable 0 M) (hF.intervalIntegrable M 1)]
    have h₁ : (∫ t : ℝ in 0..M, F t) = ∫ t : ℝ in 0..M, (M-t)*(1-t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hM] at ht
      simp only [F, max_eq_left (sub_nonneg.mpr ht.2)]
    have h₂ : (∫ t : ℝ in M..1, F t) = ∫ _ : ℝ in M..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hM'] at ht
      simp [F, max_eq_right (sub_nonpos.mpr ht.1)]
    simp [h₁,h₂,hpoly]
  have hbound : (∫ t : ℝ in 0..1, M*w t - t*w t) ≤ ∫ t : ℝ in 0..1, F t := by
    apply intervalIntegral.integral_mono_on (by norm_num) ((hi.const_mul M).sub hit)
      (hF.intervalIntegrable 0 1)
    intro t ht
    rw [← sub_mul]
    rcases le_total t M with h | h
    · simpa only [F, max_eq_left (sub_nonneg.mpr h)] using
        mul_le_mul_of_nonneg_left (hw t ht).2 (sub_nonneg.mpr h)
    · simpa only [F, max_eq_right (sub_nonpos.mpr h), zero_mul] using
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (hw t ht).1
  rw [hprice, intervalIntegral.integral_sub (hi.const_mul M) hit,
    intervalIntegral.integral_const_mul] at hbound
  change M*M - (∫ t : ℝ in 0..1, t*w t) ≤ M^2/2-M^3/6 at hbound
  linarith only [hbound, sq M]
```
