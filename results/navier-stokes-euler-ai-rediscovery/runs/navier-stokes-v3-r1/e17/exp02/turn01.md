```lean
open MeasureTheory Set Filter

private theorem restart_average_slice
    {a b Q : ℝ} (hab : a < b) {F : ℝ → ℝ} {Good : ℝ → Prop}
    (hi : IntegrableOn F (Ioo a b))
    (hQ : (∫ t in Ioo a b, F t) ≤ Q)
    (hg : ∀ᵐ t ∂volume.restrict (Ioo a b), Good t) :
    ∃ t ∈ Ioo a b, Good t ∧ F t ≤ Q / (b - a) := by
  let c := Q / (b - a)
  have hc : IntegrableOn (fun _ : ℝ => c) (Ioo a b) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have hmass : volume (Ioo a b) ≠ 0 := by
    simp [Real.volume_Ioo, sub_pos.mpr hab]
  have hconst : (∫ _ in Ioo a b, c) = Q := by
    rw [setIntegral_const]
    simp [measureReal_def, Real.volume_Ioo, (sub_pos.mpr hab).le, c,
      (sub_ne_zero.mpr hab.ne'), smul_eq_mul]
  by_contra hn
  have hlt : ∀ᵐ t ∂volume.restrict (Ioo a b), c < F t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hg] with t ht htgood
    exact lt_of_not_ge (fun h => hn ⟨t, ht, htgood, h⟩)
  have hne : (volume.restrict (Ioo a b)) {t | c < F t} ≠ 0 := by
    rw [measure_congr (ae_eq_univ.mpr hlt), Measure.restrict_apply_univ]
    exact hmass
  have hstrict : (∫ _ in Ioo a b, c) < ∫ t in Ioo a b, F t := by
    exact integral_lt_integral_of_ae_le_of_measure_setOf_lt_ne_zero hc hi
      (hlt.mono fun _ h => le_of_lt h) hne
  linarith

#check integral_mul_le_Lp_mul_Lq_of_nonneg
#check MemLp.norm_rpow
#check eLpNorm_le_eLpNorm_mul_eLpNorm
#check eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm
#check integral_rpow_eq_rpow_eLpNorm
#check MemLp.integrable_norm_rpow
```
