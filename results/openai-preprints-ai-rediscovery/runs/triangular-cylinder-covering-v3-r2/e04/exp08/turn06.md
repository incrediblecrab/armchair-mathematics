```lean
open Filter Topology

theorem edgeTilt_second_test (F : ℝ → ℝ) (J D : ℝ)
    (sat : F 0 = J)
    (cap : ∀ t : ℝ, F t ≤ J / Real.sqrt (1+t^2))
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hD : Tendsto (fun n => (F (t n) + F (-t n) - 2*F 0)/(t n)^2)
      atTop (𝓝 D)) : D ≤ -J := by
  let c (u : ℝ) := Real.sqrt (1+u^2)
  have hc (u : ℝ) : 0 < c u := by dsimp [c]; positivity
  have hc2 (u : ℝ) : (c u)^2 = 1+u^2 :=
    Real.sq_sqrt (by positivity)
  have est (u : ℝ) (hu : 0 < u) :
      (F u + F (-u) - 2*F 0)/u^2 ≤ -2*J/(c u*(1+c u)) := by
    have hm : F (-u) ≤ J / c u := by simpa [c] using cap (-u)
    have hden : 0 < 1+c u := by linarith [hc u]
    have hrat : 1-c u = -u^2/(1+c u) := by
      apply (eq_div_iff (ne_of_gt hden)).2
      nlinarith [hc2 u]
    calc
      _ ≤ (J/c u + J/c u - 2*J)/u^2 := by
        rw [sat]
        exact div_le_div_of_nonneg_right
          (sub_le_sub_right (add_le_add (cap u) hm) _) (sq_nonneg u)
      _ = (2*J*(1-c u))/(c u*u^2) := by
        field_simp [ne_of_gt (hc u), ne_of_gt hu] <;> ring
      _ = _ := by
        rw [hrat]
        field_simp [ne_of_gt (hc u), ne_of_gt hden, ne_of_gt hu] <;> ring
  have hd : Continuous (fun u : ℝ => c u*(1+c u)) := by dsimp [c]; fun_prop
  have hn (u : ℝ) : c u*(1+c u) ≠ 0 :=
    (mul_pos (hc u) (add_pos zero_lt_one (hc u))).ne'
  have hcont : Continuous (fun u : ℝ => -2*J/(c u*(1+c u))) :=
    continuous_const.div hd hn
  have hle := le_of_tendsto_of_tendsto' hD ((hcont.tendsto 0).comp ht0)
    (fun n => est (t n) (ht n))
  change D ≤ -2*J/(c 0*(1+c 0)) at hle
  norm_num [c] at hle
  linarith

theorem edgeTilt_integrated_test {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℝ → α → ℝ) (J : ℝ) (t : ℕ → ℝ)
    (ht : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hf : ∀ u, Integrable (f u) μ)
    (sat : ∫ z, f 0 z ∂μ = J)
    (cap : ∀ u, ∫ z, f u z ∂μ ≤ J / Real.sqrt (1+u^2))
    (g bound : α → ℝ) (hb : Integrable bound μ)
    (hbound : ∀ n, ∀ᵐ z ∂μ,
      ‖(f (t n) z + f (-t n) z - 2*f 0 z)/(t n)^2‖ ≤ bound z)
    (hlim : ∀ᵐ z ∂μ, Tendsto
      (fun n => (f (t n) z + f (-t n) z - 2*f 0 z)/(t n)^2) atTop (𝓝 (g z))) :
    ∫ z, g z ∂μ ≤ -J := by
  let Q (n : ℕ) (z : α) := (f (t n) z + f (-t n) z - 2*f 0 z)/(t n)^2
  have hi (n : ℕ) : Integrable (Q n) μ :=
    (((hf (t n)).add (hf (-t n))).sub ((hf 0).const_mul 2)).div_const _
  have hh : Tendsto (fun n => ∫ z, Q n z ∂μ) atTop (𝓝 (∫ z, g z ∂μ)) :=
    tendsto_integral_of_dominated_convergence bound (fun n => (hi n).aestronglyMeasurable)
      hb hbound hlim
  apply edgeTilt_second_test (fun u => ∫ z, f u z ∂μ) J _ sat cap t ht ht0
  have he (n : ℕ) : (∫ z, Q n z ∂μ) =
      ((∫ z, f (t n) z ∂μ) + (∫ z, f (-t n) z ∂μ) - 2*(∫ z, f 0 z ∂μ))/(t n)^2 := by
    simp only [Q, integral_div, integral_sub ((hf (t n)).add (hf (-t n))) ((hf 0).const_mul 2),
      integral_add (hf (t n)) (hf (-t n)), integral_const_mul]
  simpa only [he] using hh

-- A one-dimensional tilt along the other edge already forces concentration.
-- The tent bound is sup(H) ≤ twice the slice mean of the concave residual
-- H(d) = M(d) - ((s/2)^2-d^2)/2.  Here b = s/2-d.
theorem edgeTilt_slice_corner (s b M X : ℝ) (hs : 0 < s) (hs' : s ≤ 1/2)
    (hb : 0 ≤ b)
    (hpack : X ≤ ((1-s)^3-(1-2*s)^3)/(12*s))
    (htent : M - ((s/2)^2-(s/2-b)^2)/2 ≤ 2*(X-s^2/12)) :
    M ≤ b/4 + (1/2-s) := by
  have he : ((1-s)^3-(1-2*s)^3)/(12*s) - s^2/12 = (1-s)*(1-2*s)/4 := by
    field_simp
    ring
  have h := sub_le_sub_right hpack (s^2/12)
  rw [he] at h
  nlinarith only [htent,h,mul_nonneg (sub_nonneg.mpr hs') hb,
    mul_nonneg hs.le (sub_nonneg.mpr hs'), sq_nonneg b]

#check intervalIntegral.integral_mono_on
#check intervalIntegral.integral_add_adjacent_intervals
#check intervalIntegral.integral_comp_mul_deriv
#check intervalIntegral.integral_comp_mul_add
#check MeasureTheory.tendsto_integral_of_dominated_convergence
```
