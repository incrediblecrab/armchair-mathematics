```lean
namespace HalvingAction

/-- Backward particle displacement costs kinetic energy, even when each label
is stopped at a different time. Only the labels still moving at time `t`
must satisfy the volume compression bound. -/
theorem backward_stopped_displacement
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [SFinite μ]
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) :
    ∃ E : ℝ, ∀ (T : ℝ), 0 ≤ T →
      ∀ (x : A → ℝ → X) (σ : A → ℝ),
        Measurable (fun z : A × ℝ => x z.1 z.2) → Measurable σ →
        (∀ᵐ y ∂μ, σ y ∈ Icc 0 T) →
        (∀ᵐ y ∂μ, ∀ t ∈ Icc (σ y) T, HasDerivAt (x y) (v (x y t) t) t) →
        (∀ t ∈ Ioc 0 T, Measure.map (fun y => x y t)
          (μ.restrict {y | σ y < t}) ≤ volume) →
        (∫⁻ y, ENNReal.ofReal (‖x y T - x y (σ y)‖ ^ 2 / (T - σ y)) ∂μ) ≤
          ENNReal.ofReal E * ENNReal.ofReal T := by
  classical
  obtain ⟨E, hE⟩ := euler_energy_charge hs
  refine ⟨E, ?_⟩
  intro T hT x σ mx mσ times paths compress
  let V : X × ℝ → X := fun z => v z.1 (max z.2 0)
  have cclip : Continuous (fun z : X × ℝ => (z.1, max z.2 0)) :=
    continuous_fst.prodMk (continuous_snd.max continuous_const)
  have clip_into : MapsTo (fun z : X × ℝ => (z.1, max z.2 0))
      univ (univ ×ˢ Ici 0) := fun z _ => ⟨mem_univ _, le_max_right _ _⟩
  have cV : Continuous V :=
    continuousOn_univ.mp (hs.v_smooth.continuousOn.comp cclip.continuousOn clip_into)
  let K := fun z : X × ℝ => ENNReal.ofReal (‖V z‖ ^ 2)
  have mK : Measurable K := ENNReal.continuous_ofReal.measurable.comp (cV.norm.pow 2).measurable
  let W := fun (y : A) (t : ℝ) => if σ y < t then K (x y t, t) else 0
  have mW : Measurable (fun z : A × ℝ => W z.1 z.2) :=
    Measurable.ite (measurableSet_lt (mσ.comp measurable_fst) measurable_snd)
      (mK.comp (mx.prodMk measurable_snd)) measurable_const
  have slice (t : ℝ) (ht : t ∈ Ioc 0 T) :
      (∫⁻ y, W y t ∂μ) ≤ ENNReal.ofReal E := by
    have mY : Measurable (fun y => x y t) :=
      mx.comp (measurable_id.prodMk measurable_const)
    have mk : Measurable (fun z : X => K (z, t)) :=
      mK.comp (measurable_id.prodMk measurable_const)
    have cut : (fun y => W y t) =
        ({y : A | σ y < t}).indicator (fun y => K (x y t, t)) := by
      funext y
      by_cases h : σ y < t <;> simp [W, Set.indicator, h]
    rw [cut, lintegral_indicator (measurableSet_lt mσ measurable_const)]
    calc
      _ = ∫⁻ z, K (z, t) ∂(Measure.map (fun y => x y t)
          (μ.restrict {y | σ y < t})) := (lintegral_map mk mY).symm
      _ ≤ ∫⁻ z, K (z, t) := lintegral_mono' (compress t ht) le_rfl
      _ ≤ _ := by simpa only [K, V, max_eq_left ht.1.le] using hE t ht.1.le
  have cost : ∀ᵐ y ∂μ,
      ENNReal.ofReal (‖x y T - x y (σ y)‖ ^ 2 / (T - σ y)) ≤
        ∫⁻ t in Ioc 0 T, W y t := by
    filter_upwards [times, paths] with y hy dy
    rcases hy.2.eq_or_lt with he | hlt
    · simp [he]
    let w : ℝ → X := fun t => V (x y t, t)
    have dw (t : ℝ) (ht : t ∈ uIcc (σ y) T) : HasDerivAt (x y) (w t) t := by
      rw [uIcc_of_le hlt.le] at ht
      simpa only [w, V, max_eq_left (hy.1.trans ht.1)] using dy t ht
    have cx : ContinuousOn (x y) (uIcc (σ y) T) :=
      fun t ht => (dw t ht).continuousAt.continuousWithinAt
    have cw : ContinuousOn w (uIcc (σ y) T) :=
      cV.comp_continuousOn (cx.prodMk continuousOn_id)
    have endpoint := intervalIntegral.integral_eq_sub_of_hasDerivAt dw cw.intervalIntegrable
    have length : ‖x y T - x y (σ y)‖ ≤ ∫ t in (σ y)..T, ‖w t‖ := by
      rw [← endpoint]
      simp only [intervalIntegral.integral_of_le hlt.le]
      exact norm_integral_le_integral_norm _
    have action : ‖x y T - x y (σ y)‖ ^ 2 / (T - σ y) ≤
        ∫ t in (σ y)..T, ‖w t‖ ^ 2 := by
      apply (div_le_iff₀ (sub_pos.mpr hlt)).2
      simpa only [mul_comm] using
        (pow_le_pow_left₀ (norm_nonneg _) length 2).trans
          (VortexTube.projected_time_action hlt cw.norm)
    calc
      _ ≤ ENNReal.ofReal (∫ t in (σ y)..T, ‖w t‖ ^ 2) := ENNReal.ofReal_le_ofReal action
      _ = ∫⁻ t in Ioc (σ y) T, ENNReal.ofReal (‖w t‖ ^ 2) := by
        rw [intervalIntegral.integral_of_le hlt.le]
        exact ofReal_integral_eq_lintegral_ofReal (cw.norm.pow 2).intervalIntegrable.1
          (Filter.Eventually.of_forall (fun t => sq_nonneg _))
      _ = ∫⁻ t in Ioc (σ y) T, W y t := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume)
          (show MeasurableSet (Ioc (σ y) T) from measurableSet_Ioc)] with t ht
        simp only [W, if_pos ht.1, K, w]
      _ ≤ _ := lintegral_mono_set (Ioc_subset_Ioc hy.1 le_rfl)
  calc
    _ ≤ ∫⁻ y, ∫⁻ t in Ioc 0 T, W y t ∂volume ∂μ := lintegral_mono_ae cost
    _ = ∫⁻ t in Ioc 0 T, ∫⁻ y, W y t ∂μ :=
      lintegral_lintegral_swap (f := fun y t => W y t) mW.aemeasurable
    _ ≤ ∫⁻ _t in Ioc (0 : ℝ) T, ENNReal.ofReal E := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume)
        (show MeasurableSet (Ioc (0 : ℝ) T) from measurableSet_Ioc)] with t ht
      exact slice t ht
    _ = _ := by simp [Real.volume_Ioc]

end HalvingAction
```
