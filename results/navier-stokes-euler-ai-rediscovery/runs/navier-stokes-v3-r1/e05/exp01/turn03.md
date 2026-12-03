```lean
open Set MeasureTheory
open scoped ENNReal

namespace FiniteRestart

-- The mixing measure can include both an atom in the start time (initial
-- data) and a continuous distribution in the start time (Duhamel forcing).
theorem mixture_sq_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (F : α → ℝ → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) (c : ℝ≥0∞)
    (hp : ∀ x y, (∫⁻ t : ℝ, F x t * F y t) ≤ c) :
    (∫⁻ t : ℝ, (∫⁻ x, F x t ∂μ)^2) ≤ c * (μ univ)^2 := by
  let J := fun t => ∫⁻ x, F x t ∂μ
  have hswap : Measurable (fun z : ℝ × α => F z.2 z.1) :=
    hF.comp (measurable_snd.prodMk measurable_fst)
  have hrow (t : ℝ) : Measurable (fun x => F x t) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have hcol (x : α) : Measurable (F x) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hJ : Measurable J := hswap.lintegral_prod_right'
  calc
    _ = ∫⁻ t : ℝ, ∫⁻ x, F x t * J t ∂μ := by
      apply lintegral_congr
      intro t
      rw [lintegral_mul_const _ (hrow t), pow_two]
    _ = ∫⁻ x, ∫⁻ t : ℝ, F x t * J t ∂volume ∂μ :=
      lintegral_lintegral_swap (f := fun t x => F x t * J t)
        (hswap.mul (hJ.comp measurable_fst)).aemeasurable
    _ ≤ ∫⁻ _x, ∫⁻ _y, c ∂μ ∂μ := by
      apply lintegral_mono
      intro x
      calc
        _ = ∫⁻ t : ℝ, ∫⁻ y, F x t * F y t ∂μ := by
          apply lintegral_congr
          intro t
          exact (lintegral_const_mul _ (hrow t)).symm
        _ = ∫⁻ y, ∫⁻ t : ℝ, F x t * F y t ∂volume ∂μ :=
          lintegral_lintegral_swap (f := fun t y => F x t * F y t)
            (((hcol x).comp measurable_fst).mul hswap).aemeasurable
        _ ≤ _ := lintegral_mono (hp x)
    _ = _ := by simp [pow_two, mul_assoc]

#check Measurable.lintegral_prod_right'
#check Measurable.lintegral_prod_right
#check ENNReal.ofReal_mul
#check ENNReal.ofReal_le_ofReal
#check integral_Ioi_comp_add_left
#check integral_Ioi_of_hasDerivAt_of_tendsto'
#check integral_Ioi_of_hasDerivAt_of_tendsto
#check Real.sqrt_div
#check Real.sqrt_le_sqrt

end FiniteRestart
```
