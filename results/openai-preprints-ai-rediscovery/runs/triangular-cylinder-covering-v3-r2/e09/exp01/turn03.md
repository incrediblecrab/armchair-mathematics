```lean
-- Normalize total height and equator area to 1. On either half let x run
-- from 0 at the pole to 1 at the equator. A residual triangle of scale r
-- contributes r to the saved strip width and r² to the remaining slice area.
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
  rw [intervalIntegral.integral_sub (continuous_id.intervalIntegrable _ _)
    ((continuous_id.pow 2).intervalIntegrable _ _), integral_id, integral_pow,
    intervalIntegral.integral_const]
  norm_num [smul_eq_mul]

-- It therefore suffices to bound the oblique-covered volume by U/(2F)+1/24,
-- where U and F are footprint and full oblique shadow in equator-area units.
-- This does not require the footprint to be convex or the two sweeps disjoint.
theorem bipyramid_no_gap_of_chord_cap (saved residual U F S : ℝ)
    (hstrip : saved - residual ≤ 5/24)
    (hcover : residual ≤ U/(2*F) + 1/24)
    (hcost : 1 - 2*saved ≤ S) :
    (1/2 : ℝ) ≤ S + U/F := by
  have he : U/(2*F) = (U/F)/2 := by ring
  linarith only [hstrip, hcover, hcost, he]
```
