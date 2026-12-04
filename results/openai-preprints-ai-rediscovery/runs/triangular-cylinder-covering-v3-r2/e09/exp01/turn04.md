```lean
theorem bipyramid_strip_moment (r : ℝ → ℝ)
    (hr : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ x)
    (h₁ : IntervalIntegrable (fun x => r x - (r x)^2) volume 0 (1/2 : ℝ))
    (h₂ : IntervalIntegrable (fun x => r x - (r x)^2) volume (1/2 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, r x - (r x)^2) ≤ 5/24 := by
  have hc : Continuous (fun x : ℝ => x - x^2) := by fun_prop
  have hlow : (∫ x in (0 : ℝ)..(1/2), r x - (r x)^2) ≤
      ∫ x in (0 : ℝ)..(1/2), x - x^2 := by
    apply intervalIntegral.integral_mono_on (by norm_num) h₁ (hc.intervalIntegrable _ _)
    intro x hx
    have hx' := hr x ⟨hx.1, by linarith [hx.2]⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx')
      (show 0 ≤ 1 - x - r x by linarith [hx.2])]
  have hhigh : (∫ x in (1/2 : ℝ)..1, r x - (r x)^2) ≤
      ∫ _ in (1/2 : ℝ)..1, (1/4 : ℝ) := by
    apply intervalIntegral.integral_mono_on (by norm_num) h₂ intervalIntegrable_const
    intro x _
    nlinarith only [sq_nonneg (r x - 1/2)]
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  refine (add_le_add hlow hhigh).trans ?_
  have hi : IntervalIntegrable (fun x : ℝ => x) volume 0 (1/2 : ℝ) :=
    continuous_id.intervalIntegrable _ _
  have hs : IntervalIntegrable (fun x : ℝ => x^2) volume 0 (1/2 : ℝ) :=
    (by fun_prop : Continuous (fun x : ℝ => x^2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi hs, integral_id, integral_pow,
    intervalIntegral.integral_const]
  norm_num [smul_eq_mul]

theorem bipyramid_no_gap_of_chord_cap (saved residual U F S : ℝ)
    (hstrip : saved - residual ≤ 5/24)
    (hcover : residual ≤ U/(2*F) + 1/24)
    (hcost : 1 - 2*saved ≤ S) :
    (1/2 : ℝ) ≤ S + U/F := by
  have he : U/(2*F) = (U/F)/2 := by ring
  linarith only [hstrip, hcover, hcost, he]

-- The sharp one-cylinder volume-fraction bound implies the required cap.
-- For f=U/F the cubic lies below its tangent at f=1/4; the exact slack
-- is (sqrt f - 1/2)^2 * (2*sqrt f + 1/2).
theorem bipyramid_chord_cap_of_fiber_bound (residual f : ℝ) (hf : 0 ≤ f)
    (h : 3*residual ≤ 3*f - 2*f*Real.sqrt f) :
    residual ≤ f/2 + 1/24 := by
  have hs := Real.sq_sqrt hf
  have hid : 3*(f/2 + 1/24) - (3*f - 2*f*Real.sqrt f) =
      (Real.sqrt f - 1/2)^2 * (2*Real.sqrt f + 1/2) := by
    nth_rw 1 [← hs]
    ring_nf
    nlinarith only [hs, congrArg (fun x : ℝ => x * Real.sqrt f) hs]
  have hp : 0 ≤ (Real.sqrt f - 1/2)^2 * (2*Real.sqrt f + 1/2) := by positivity
  linarith only [h, hid, hp]
```
