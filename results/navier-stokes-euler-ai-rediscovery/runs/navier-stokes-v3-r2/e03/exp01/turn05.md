```lean
private theorem loop_param_deriv {F D : ℝ → ℝ → ℝ} {a s b : ℝ}
    (hs : s ∈ Ioo a b)
    (hF : ∀ z ∈ Ioo a b, ContinuousOn (F z) (Icc 0 1))
    (hD : ContinuousOn (fun q : ℝ × ℝ => D q.1 q.2) (Icc a b ×ˢ Icc 0 1))
    (hd : ∀ z ∈ Ioo a b, ∀ u ∈ Icc 0 1, HasDerivAt (fun w => F w u) (D z u) z) :
    HasDerivAt (fun z => ∫ u in (0:ℝ)..1, F z u) (∫ u in (0:ℝ)..1, D s u) s := by
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
  have intSlice {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) : Integrable g μ := by
    have hg' : ContinuousOn g (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
    exact (hg'.intervalIntegrable (μ := volume)).1
  have hn := Ioo_mem_nhds hs.1 hs.2
  have hθ : ∀ᵐ u ∂μ, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hm : ∀ᶠ z in nhds s, AEStronglyMeasurable (F z) μ := by
    filter_upwards [hn] with z hz
    exact (intSlice (hF z hz)).aestronglyMeasurable
  have hDs : ContinuousOn (D s) (Icc 0 1) := by
    have hmap : Continuous (fun u : ℝ => (s, u)) := by fun_prop
    exact hD.comp hmap.continuousOn (fun u hu => ⟨⟨hs.1.le, hs.2.le⟩, hu⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hD.norm
  have hbound : ∀ᵐ u ∂μ, ∀ z ∈ Ioo a b, ‖D z u‖ ≤ M := by
    filter_upwards [hθ] with u hu
    intro z hz
    exact hM ⟨(z, u), ⟨⟨hz.1.le, hz.2.le⟩, ⟨hu.1.le, hu.2⟩⟩, rfl⟩
  have hdiff : ∀ᵐ u ∂μ, ∀ z ∈ Ioo a b, HasDerivAt (fun w => F w u) (D z u) z := by
    filter_upwards [hθ] with u hu
    exact fun z hz => hd z hz u ⟨hu.1.le, hu.2⟩
  have hMi : Integrable (fun _ : ℝ => M) μ := intSlice continuousOn_const
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (intSlice (hF s hs)) (intSlice hDs).aestronglyMeasurable hbound hMi hdiff).2
  simpa only [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1), μ] using hh

private theorem loop_laplacian_bound {B Q : ℝ → V} {M length : ℝ}
    (hB : Continuous B) (hQ : Continuous Q) (hM : 0 ≤ M)
    (hBbound : ∀ u ∈ Icc 0 1, ‖B u‖ ≤ M)
    (hLen : (∫ u in (0:ℝ)..1, ‖Q u‖) ≤ length) :
    |∫ u in (0:ℝ)..1, inner ℝ (B u) (Q u)| ≤ M * length := by
  have hi : Continuous (fun u => inner ℝ (B u) (Q u)) := by fun_prop
  have hq : Continuous (fun u => M * ‖Q u‖) := continuous_const.mul hQ.norm
  calc
    |∫ u in (0:ℝ)..1, inner ℝ (B u) (Q u)| ≤
        ∫ u in (0:ℝ)..1, ‖inner ℝ (B u) (Q u)‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ u in (0:ℝ)..1, M * ‖Q u‖ := by
      apply intervalIntegral.integral_mono_on zero_le_one (hi.norm.intervalIntegrable ..)
        (hq.intervalIntegrable ..)
      intro u hu
      exact (abs_real_inner_le_norm ..).trans
        (mul_le_mul_of_nonneg_right (hBbound u hu) (norm_nonneg _))
    _ = M * ∫ u in (0:ℝ)..1, ‖Q u‖ := intervalIntegral.integral_const_mul ..
    _ ≤ M * length := mul_le_mul_of_nonneg_left hLen hM

#check intervalIntegral.integral_eq_sub_of_hasDerivAt
#check HasDerivAt.prodMk
#check HasFDerivAt.prodMk
#check ContDiffAt.isSymmSndFDerivAt
#check InnerProductSpace.toDual_apply_apply
```
