```lean
open Set MeasureTheory
open scoped Interval

namespace FiniteRestart

theorem dissipation_slice {G : ℝ → ℝ} {D H : ℝ} (hH : 0 < H)
    (hc : ContinuousOn G (Icc H (2 * H)))
    (hbudget : (∫ t in H..2 * H, G t) ≤ D) :
    ∃ a ∈ Icc H (2 * H), G a ≤ D / H := by
  have hh : H ≤ 2 * H := by linarith
  obtain ⟨a, ha, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hh) hc
  have hi : IntervalIntegrable G volume H (2 * H) :=
    (show ContinuousOn G (uIcc H (2 * H)) by
      rwa [uIcc_of_le hh]).intervalIntegrable
  refine ⟨a, ha, (le_div_iff₀ hH).2 ?_⟩
  calc
    G a * H = ∫ _t in H..2 * H, G a := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ ∫ t in H..2 * H, G t :=
      intervalIntegral.integral_mono_on hh intervalIntegrable_const hi
        (fun t ht => hmin ht)
    _ ≤ D := hbudget

#check integral_exp_mul_Ioi
#check Real.integral_exp_mul_Ioi
#check integrableOn_exp_mul_Ioi
#check integral_Ioi_rpow_of_lt
#check integral_mul_le_sqrt_integral_sq_mul_sqrt_integral_sq
#check ENNReal.lintegral_mul_le_Lp_mul_Lq
#check lintegral_lintegral_swap
#check integral_integral_swap

end FiniteRestart
```
