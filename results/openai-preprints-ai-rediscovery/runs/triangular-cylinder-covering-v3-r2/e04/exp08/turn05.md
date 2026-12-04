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
  have hcont : Continuous (fun u : ℝ => -2*J/(c u*(1+c u))) :=
    continuous_const.div hd (fun u => ne_of_gt (mul_pos (hc u) (by linarith [hc u])))
  have hlim := (hcont.tendsto 0).comp ht0
  have hle := le_of_tendsto_of_tendsto' hD hlim (fun n => est (t n) (ht n))
  norm_num [c] at hle
  linarith

-- Dimensionless radial coordinate z = 2*|projected coordinate|/s.
-- On each of [0,1] and [1,infinity) move mass as far left as the
-- density cap allows. The two thresholds are respectively 1-m,1+m,
-- where m is the probability outside the uniform interval.
theorem edgeTilt_bathtub_piece {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F B W : α → ℝ) (k : ℝ)
    (hf : Integrable F μ) (hb : Integrable B μ)
    (hwf : Integrable (fun z => W z * F z) μ)
    (hwb : Integrable (fun z => W z * B z) μ)
    (hm : ∫ z, F z ∂μ = ∫ z, B z ∂μ)
    (h : ∀ᵐ z ∂μ, 0 ≤ (W z-k)*(F z-B z)) :
    ∫ z, W z*B z ∂μ ≤ ∫ z, W z*F z ∂μ := by
  have hle : (fun z => W z*B z-k*B z) ≤ᵐ[μ] (fun z => W z*F z-k*F z) := by
    filter_upwards [h] with z hz
    dsimp
    linarith only [show (W z-k)*(F z-B z) =
      W z*F z-k*F z-(W z*B z-k*B z) by ring, hz]
  have hi := integral_mono_ae (hwb.sub (hb.const_mul k)) (hwf.sub (hf.const_mul k)) hle
  simp only [integral_sub hwb (hb.const_mul k), integral_sub hwf (hf.const_mul k),
    integral_const_mul, hm] at hi
  linarith

theorem edgeTilt_seam_stability (s m q X D W : ℝ)
    (hs : 0 < s) (hq : 0 ≤ q)
    (hx : X ≤ ((1-s)^3 - (1-2*s)^3)/(12*s))
    (hd : D = s^2/12) (hw : W = (1-q)*D + q*X)
    (hpack : ((1-m)^3+(1+m)^3-1)/3 ≤ 4*W/s^2) :
    2*s^2*m^2 ≤ q*(1-s)*(1-2*s) := by
  have he : ((1-s)^3 - (1-2*s)^3)/(12*s) - s^2/12 = (1-s)*(1-2*s)/4 := by
    field_simp
    ring
  have hq' := mul_le_mul_of_nonneg_left hx hq
  have ht := (le_div_iff₀ (sq_pos_of_pos hs)).1 hpack
  rw [hd] at hw
  nlinarith only [he, hq', ht, hw,
    show q * (((1-s)^3 - (1-2*s)^3)/(12*s) - s^2/12) =
      q * ((1-s)*(1-2*s)/4) by rw [he]]
```


