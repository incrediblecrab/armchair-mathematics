```lean
open scoped ENNReal

noncomputable def capRadialWeight (z : VoxelPlane) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (Real.pi * Real.sqrt (1 - (z 0)^2 - (z 1)^2)))

theorem capRadial_line (chord : ∀ R : ℝ, 0 < R →
    (∫⁻ y : ℝ in Ioo (-R) R,
      ENNReal.ofReal (1 / (Real.pi * Real.sqrt (R^2-y^2)))) = 1) (q : ℝ) :
    (∫⁻ y : ℝ, ENNReal.ofReal (1 / (Real.pi * Real.sqrt (q-y^2)))) =
      if 0 < q then 1 else 0 := by
  by_cases hq : 0 < q
  · rw [if_pos hq]
    let R := Real.sqrt q
    have hR : 0 < R := Real.sqrt_pos.mpr hq
    have hsq : R^2 = q := Real.sq_sqrt hq.le
    rw [← hsq]
    rw [← chord R hR, ← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ Ioo (-R) R
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have h : R^2-y^2 ≤ 0 := by
        by_cases hleft : y ≤ -R
        · nlinarith only [mul_self_le_mul_self hR.le (show R ≤ -y by linarith)]
        · have hright : R ≤ y := by
            by_contra! hh
            exact hy ⟨lt_of_not_ge hleft, hh⟩
          nlinarith only [mul_self_le_mul_self hR.le hright]
      simp [Real.sqrt_eq_zero_of_nonpos h]
  · have hh (y : ℝ) : Real.sqrt (q-y^2) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_nonneg y])
    simp [hh, hq]

-- A test-function identity, not merely a total-mass calculation.
theorem capRadial_first_marginal (chord : ∀ R : ℝ, 0 < R →
    (∫⁻ y : ℝ in Ioo (-R) R,
      ENNReal.ofReal (1 / (Real.pi * Real.sqrt (R^2-y^2)))) = 1)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : VoxelPlane, F (z 0) * capRadialWeight z) =
      ∫⁻ x in Ioo (-1 : ℝ) 1, F x := by
  let G := fun z : ℝ × ℝ => F z.1 *
    ENNReal.ofReal (1 / (Real.pi * Real.sqrt (1-z.1^2-z.2^2)))
  have hG : Measurable G := by dsimp [G]; fun_prop
  calc
    _ = ∫⁻ p : ℝ × ℝ, G p :=
      (volume_preserving_finTwoArrow ℝ).lintegral_comp hG
    _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, G (x,y) := by
      rw [Measure.volume_eq_prod ℝ ℝ, lintegral_prod G hG.aemeasurable]
    _ = _ := by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro x
      dsimp only [G]
      rw [lintegral_const_mul _ (by fun_prop), capRadial_line chord]
      by_cases hx : x ∈ Ioo (-1 : ℝ) 1
      · have hp : 0 < 1-x^2 := by
          nlinarith only [mul_pos (show 0 < 1+x by linarith [hx.1])
            (show 0 < 1-x by linarith [hx.2])]
        simp [hp, hx]
      · have hp : ¬ 0 < 1-x^2 := by
          intro h
          apply hx
          constructor
          · by_contra! hl
            nlinarith only [h,mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1)
              (show 1 ≤ -x by linarith)]
          · by_contra! hr
            nlinarith only [h,mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hr]
        simp [hp, hx]

-- Every unit marginal is the same. The determinant-one matrix makes this
-- usable directly in the chart of capSlice_chart, without a sphere API.
theorem capRadial_rotate (a b : ℝ) (hab : a^2+b^2=1)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z : VoxelPlane, F (a*z 0+b*z 1) * capRadialWeight z) =
      ∫⁻ z : VoxelPlane, F (z 0) * capRadialWeight z := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;-b,a]
  have hdet : M.det = 1 := by
    simp [M, Matrix.det_fin_two]
    nlinarith only [hab]
  have hmp : MeasurePreserving M.toLin' volume volume := by
    refine ⟨M.toLin'.continuous_of_finiteDimensional.measurable, ?_⟩
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; norm_num), hdet]
    simp
  let G := fun z : VoxelPlane => F (z 0) * capRadialWeight z
  have hG : Measurable G := by dsimp [G,capRadialWeight]; fun_prop
  rw [← hmp.lintegral_comp hG]
  apply lintegral_congr
  intro z
  have h0 : M.toLin' z 0 = a*z 0+b*z 1 := by
    simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : M.toLin' z 1 = -b*z 0+a*z 1 := by
    simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hs : (M.toLin' z 0)^2+(M.toLin' z 1)^2 = (z 0)^2+(z 1)^2 := by
    rw [h0,h1]
    linear_combination ((z 0)^2+(z 1)^2)*hab
  dsimp only [G,capRadialWeight]
  rw [h0, show 1-(M.toLin' z 0)^2-(M.toLin' z 1)^2 = 1-(z 0)^2-(z 1)^2 by linarith]
```
