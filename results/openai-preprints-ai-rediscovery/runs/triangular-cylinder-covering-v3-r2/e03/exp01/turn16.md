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
    rw [← hsq, ← chord R hR, ← lintegral_indicator measurableSet_Ioo]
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
  rw [show 1-(M.toLin' z 0)^2-(M.toLin' z 1)^2 = 1-(z 0)^2-(z 1)^2 by linarith, h0]

noncomputable def capDiskLaw : Measure VoxelPlane :=
  ENNReal.ofReal (1/2 : ℝ) • volume.withDensity capRadialWeight

theorem capDiskLaw_cdf (chord : ∀ R : ℝ, 0 < R →
    (∫⁻ y : ℝ in Ioo (-R) R,
      ENNReal.ofReal (1 / (Real.pi * Real.sqrt (R^2-y^2)))) = 1)
    (a b q : ℝ) (hab : a^2+b^2=1) :
    capDiskLaw {z | a*z 0+b*z 1 < q} =
      ENNReal.ofReal (min 1 (max (q+1) 0 / 2)) := by
  let S : Set VoxelPlane := {z | a*z 0+b*z 1 < q}
  let F : ℝ → ℝ≥0∞ := (Iio q).indicator (fun _ => 1)
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have hF : Measurable F := measurable_const.indicator measurableSet_Iio
  have hInt : (∫⁻ z in S, capRadialWeight z) =
      volume (Ioo (-1 : ℝ) (min 1 q)) := by
    calc
      _ = ∫⁻ z : VoxelPlane, F (a*z 0+b*z 1) * capRadialWeight z := by
        rw [← lintegral_indicator hS]
        apply lintegral_congr
        intro z
        by_cases hz : a*z 0+b*z 1 < q <;> simp [F,S,hz]
      _ = ∫⁻ z : VoxelPlane, F (z 0) * capRadialWeight z :=
        capRadial_rotate a b hab F hF
      _ = ∫⁻ x in Ioo (-1 : ℝ) 1, F x := capRadial_first_marginal chord F hF
      _ = _ := by
        dsimp only [F]
        rw [lintegral_indicator measurableSet_Iio, lintegral_const,
          Measure.restrict_apply_univ, one_mul, Measure.restrict_apply measurableSet_Iio]
        congr 1
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo, lt_min_iff]
        tauto
  change (ENNReal.ofReal (1/2 : ℝ) • volume.withDensity capRadialWeight) S = _
  rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ hS, hInt, Real.volume_Ioo]
  by_cases hq : q ≤ -1
  · rw [min_eq_right (by linarith : q ≤ 1), max_eq_right (by linarith : q+1 ≤ 0),
      ENNReal.ofReal_eq_zero.mpr (by linarith : q - -1 ≤ 0)]
    norm_num
  · rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
    congr 1
    simp only [min_def, max_def]
    split_ifs <;> linarith
```
