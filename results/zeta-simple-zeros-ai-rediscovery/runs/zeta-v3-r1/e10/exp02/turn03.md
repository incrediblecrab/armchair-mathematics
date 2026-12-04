```lean
namespace BandFourier

open MeasureTheory
open scoped FourierTransform InnerProductSpace

local notation "P₂" => Lp ℂ 2 (volume : Measure ℝ)

theorem norm_sq_as_integral (g : P₂) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  calc
    ‖g‖ ^ 2 = ⟪g, g⟫_ℝ := (real_inner_self_eq_norm_sq g).symm
    _ = _ := by simp only [MeasureTheory.L2.inner_def, real_inner_self_eq_norm_sq]

theorem fourier_isometry (g : P₂) : ‖(𝓕 g : P₂)‖ = ‖g‖ := by
  first | solve | simp | exact?

theorem fourier_agrees (f : ℝ → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2) :
    ⇑(𝓕 (h₂.toLp f) : P₂) =ᵐ[volume] 𝓕 f := by
  have h₁' : MemLp f 1 := memLp_one_iff_integrable.mpr h₁
  first | exact? | symm; exact?

theorem ordinary_plancherel (f : ℝ → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (∫ t : ℝ, ‖𝓕 f t‖ ^ 2) = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  calc
    _ = ∫ t : ℝ, ‖(𝓕 (h₂.toLp f) : P₂) t‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [fourier_agrees f h₁ h₂] with t ht
      rw [ht]
    _ = ‖(𝓕 (h₂.toLp f) : P₂)‖ ^ 2 := (norm_sq_as_integral _).symm
    _ = ‖h₂.toLp f‖ ^ 2 := by rw [fourier_isometry]
    _ = ∫ x : ℝ, ‖(h₂.toLp f) x‖ ^ 2 := norm_sq_as_integral _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]

#check Real.fourier_eq
#check Real.fourier_real_eq
#check VectorFourier.fourierIntegral
#check Real.fourierChar
#check Real.fourierChar_apply
#check MeasureTheory.integral_add_right_eq_self
#check MeasureTheory.integral_sub_right_eq_self
#check MeasureTheory.memLp_indicator_const
#check MeasureTheory.memLp_finsetSum
#check MeasureTheory.integrable_finsetSum

set_option maxHeartbeats 1500000 in
#find 𝓕 (fun x : ℝ => (_ : ℝ → ℂ) (x + _)) _ = _
set_option maxHeartbeats 1500000 in
#find 𝓕 (fun x : ℝ => (_ : ℝ → ℂ) (x - _)) _ = _

end BandFourier
```
