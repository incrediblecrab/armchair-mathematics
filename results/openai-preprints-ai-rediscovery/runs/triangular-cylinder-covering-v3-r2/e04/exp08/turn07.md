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
  have hc2 (u : ℝ) : (c u)^2 = 1+u^2 := Real.sq_sqrt (by positivity)
  have est (u : ℝ) (hu : 0 < u) :
      (F u + F (-u) - 2*F 0)/u^2 ≤ -2*J/(c u*(1+c u)) := by
    have hm : F (-u) ≤ J / c u := by simpa [c] using cap (-u)
    have hden : 0 < 1+c u := add_pos zero_lt_one (hc u)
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
        field_simp [ne_of_gt (hc u), ne_of_gt hden, ne_of_gt hu]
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
    have ha : Integrable (fun z => f (t n) z + f (-t n) z) μ :=
      (hf (t n)).add (hf (-t n))
    have hb' : Integrable (fun z => 2*f 0 z) μ := (hf 0).const_mul 2
    have h₁ : (∫ z, f (t n) z + f (-t n) z - 2*f 0 z ∂μ) =
        (∫ z, f (t n) z + f (-t n) z ∂μ) - (∫ z, 2*f 0 z ∂μ) :=
      integral_sub ha hb'
    have h₂ : (∫ z, f (t n) z + f (-t n) z ∂μ) =
        (∫ z, f (t n) z ∂μ) + (∫ z, f (-t n) z ∂μ) := integral_add (hf _) (hf _)
    have h₃ : (∫ z, 2*f 0 z ∂μ) = 2*(∫ z, f 0 z ∂μ) := integral_const_mul _ _
    simp only [Q, integral_div, h₁, h₂, h₃]
  simpa only [he] using hh

private theorem edgeTilt_int4 (a b A B C D : ℝ) (i j k l : ℕ) :
    (∫ x in a..b, A*x^i+B*x^j+C*x^k+D*x^l) =
      A*((b^(i+1)-a^(i+1))/((i:ℝ)+1)) + B*((b^(j+1)-a^(j+1))/((j:ℝ)+1)) +
      C*((b^(k+1)-a^(k+1))/((k:ℝ)+1)) + D*((b^(l+1)-a^(l+1))/((l:ℝ)+1)) := by
  simp (disch := (apply Continuous.intervalIntegrable; fun_prop)) only
    [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_pow,
     Nat.cast_add, Nat.cast_one]

theorem edgeTilt_triangle_integral :
    4*(∫ s in (0:ℝ)..1/2, ∫ d in -(s/2)..s/2,
      ((s+2*d)*(s-2*d)*(1-2*s))^3) = 1/184800 := by
  have subint (s : ℝ) : (∫ d in -(s/2)..s/2, ((s+2*d)*(s-2*d)*(1-2*s))^3) =
      (16/35)*s^7*(1-2*s)^3 := by
    calc
      _ = ∫ d in -(s/2)..s/2, ((1-2*s)^3*s^6)*d^0 +
          (-12*(1-2*s)^3*s^4)*d^2 + (48*(1-2*s)^3*s^2)*d^4 +
          (-64*(1-2*s)^3)*d^6 := by
            apply intervalIntegral.integral_congr
            intro d hd
            ring
      _ = _ := by rw [edgeTilt_int4]; norm_num <;> ring
  have expn (s : ℝ) : (16/35)*s^7*(1-2*s)^3 =
      (16/35)*s^7 + (-96/35)*s^8 + (192/35)*s^9 + (-128/35)*s^10 := by ring
  simp only [subint, expn, edgeTilt_int4]
  norm_num

theorem edgeTilt_slice_second_zero (s : ℝ) :
    (∫ d in -(s/2)..s/2, (1-2*s)^3*(-24*s^4+576*s^2*d^2-1920*d^4)) = 0 := by
  calc
    _ = ∫ d in -(s/2)..s/2, (-24*(1-2*s)^3*s^4)*d^0 +
        (576*(1-2*s)^3*s^2)*d^2 + (-1920*(1-2*s)^3)*d^4 + 0*d^0 := by
          apply intervalIntegral.integral_congr
          intro d hd
          ring
    _ = _ := by rw [edgeTilt_int4]; norm_num <;> ring

-- No conditional axial second moment depending only on the height s
-- can pass even the tilt parallel to the opposite edge.
theorem edgeTilt_reject_slice_only (M : ℝ → ℝ) :
    ¬ ((∫ s in (0:ℝ)..1/2, ∫ d in -(s/2)..s/2,
          M s*((1-2*s)^3*(-24*s^4+576*s^2*d^2-1920*d^4))) ≤
       -(∫ s in (0:ℝ)..1/2, ∫ d in -(s/2)..s/2, ((s+2*d)*(s-2*d)*(1-2*s))^3)) := by
  have hz (s : ℝ) : (∫ d in -(s/2)..s/2,
      M s*((1-2*s)^3*(-24*s^4+576*s^2*d^2-1920*d^4))) = 0 := by
    rw [intervalIntegral.integral_const_mul, edgeTilt_slice_second_zero, mul_zero]
  intro h
  simp only [hz, intervalIntegral.integral_zero] at h
  linarith only [h, edgeTilt_triangle_integral]
```
