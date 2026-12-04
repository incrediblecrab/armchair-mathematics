```lean
/-- A backward material chart need only satisfy the volume bound on its surviving
labels. Almost every such path has a finite action controlling all its time
increments simultaneously. In particular it cannot escape to infinity at its
lower endpoint. This does not assume an energy inequality relative to the
initial datum. -/
theorem EulerGlobalSol.backward_chart_action
    {u₀ : HalvingAction.X → HalvingAction.X}
    {v : HalvingAction.X → ℝ → HalvingAction.X}
    {p : HalvingAction.X → ℝ → ℝ} (hs : EulerGlobalSol u₀ v p)
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [SFinite μ]
    (Y : A → ℝ → HalvingAction.X) (b : A → ℝ) (T : ℝ)
    (mY : Measurable (Function.uncurry Y)) (mb : Measurable b)
    (hb : ∀ a, 0 ≤ b a)
    (compression : ∀ t ∈ Ioc 0 T,
      Measure.map (fun a => Y a t) (μ.restrict {a | b a < t}) ≤ volume)
    (path : ∀ a t, b a < t → t ≤ T → HasDerivAt (Y a) (v (Y a t) t) t) :
    ∃ (E : ℝ) (K : A → ENNReal),
      (∀ t ≥ 0, (∫⁻ x, ENNReal.ofReal (‖v x t‖ ^ 2)) ≤ ENNReal.ofReal E) ∧
      Measurable K ∧
      (∫⁻ a, K a ∂μ) ≤ ENNReal.ofReal E * ENNReal.ofReal T ∧
      ∀ᵐ a ∂μ, K a < ⊤ ∧ ∀ s t : ℝ, b a < s → s ≤ t → t ≤ T →
        ‖Y a t - Y a s‖ ^ 2 ≤ (t - s) * (K a).toReal := by
  classical
  obtain ⟨E, hE⟩ := HalvingAction.euler_energy_charge hs
  let V : HalvingAction.X × ℝ → HalvingAction.X := fun z => v z.1 (max z.2 0)
  have cV : Continuous V := by
    let L : HalvingAction.X × ℝ → HalvingAction.X × ℝ :=
      fun z => (z.1, max z.2 0)
    have cL : Continuous L := continuous_fst.prodMk (continuous_snd.max continuous_const)
    have mL : MapsTo L univ (univ ×ˢ Ici (0 : ℝ)) := by
      intro z _
      refine ⟨mem_univ _, ?_⟩
      change 0 ≤ max z.2 0
      exact le_max_right _ _
    exact continuousOn_univ.mp (hs.v_smooth.continuousOn.comp cL.continuousOn mL)
  let W (a : A) (t : ℝ) : ENNReal :=
    if b a < t then ENNReal.ofReal (‖V (Y a t, t)‖ ^ 2) else 0
  have mW : Measurable (Function.uncurry W) := by
    have mVY : Measurable (fun z : A × ℝ => V (Y z.1 z.2, z.2)) :=
      cV.measurable.comp (mY.prodMk measurable_snd)
    change Measurable (fun z : A × ℝ => if b z.1 < z.2 then
      ENNReal.ofReal (‖V (Y z.1 z.2, z.2)‖ ^ 2) else 0)
    refine Measurable.ite (measurableSet_lt (mb.comp measurable_fst) measurable_snd)
      ?_ measurable_const
    fun_prop
  have cap (t : ℝ) (ht : t ∈ Ioc 0 T) :
      (∫⁻ a, W a t ∂μ) ≤ ENNReal.ofReal E := by
    let f : HalvingAction.X → ENNReal := fun x => ENNReal.ofReal (‖V (x, t)‖ ^ 2)
    have mf : Measurable f := by
      have cvt : Continuous (fun x : HalvingAction.X => V (x, t)) :=
        cV.comp (continuous_id.prodMk continuous_const)
      dsimp only [f]
      fun_prop
    have my : Measurable (fun a => Y a t) :=
      mY.comp (measurable_id.prodMk measurable_const)
    have hB : MeasurableSet {a : A | b a < t} := measurableSet_lt mb measurable_const
    calc
      (∫⁻ a, W a t ∂μ) =
          ∫⁻ a, {y : A | b y < t}.indicator (fun y => f (Y y t)) a ∂μ := by
            apply lintegral_congr_ae
            filter_upwards [] with a
            by_cases h : b a < t <;> simp [W, f, Set.indicator, h]
      _ = ∫⁻ a in {a : A | b a < t}, f (Y a t) ∂μ := lintegral_indicator hB _
      _ = ∫⁻ x, f x ∂(Measure.map (fun a => Y a t) (μ.restrict {a | b a < t})) :=
        (lintegral_map mf my).symm
      _ ≤ ∫⁻ x, f x := lintegral_mono' (compression t ht) le_rfl
      _ ≤ ENNReal.ofReal E := by
        simpa only [f, V, max_eq_left ht.1.le] using hE t ht.1.le
  let K (a : A) : ENNReal := ∫⁻ t in Ioc (0 : ℝ) T, W a t
  have mK : Measurable K := by
    dsimp only [K]
    first | exact mW.lintegral_prod_right | exact mW.lintegral_prod_right' | fun_prop
  have cost : (∫⁻ a, K a ∂μ) ≤ ENNReal.ofReal E * ENNReal.ofReal T := by
    calc
      _ = ∫⁻ t in Ioc 0 T, ∫⁻ a, W a t ∂μ :=
        lintegral_lintegral_swap (f := W) mW.aemeasurable
      _ ≤ ∫⁻ _t in Ioc 0 T, ENNReal.ofReal E := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
        exact cap t ht
      _ = _ := by simp [Real.volume_Ioc]
  have fin : (∫⁻ a, K a ∂μ) ≠ ⊤ :=
    (cost.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)).ne
  have afin : ∀ᵐ a ∂μ, K a < ⊤ := by
    first
    | exact ae_lt_top mK fin
    | exact ae_lt_top' mK.aemeasurable fin
    | exact ae_lt_top mK.aemeasurable fin
    | exact ae_lt_top' mK fin
  refine ⟨E, K, hE, mK, cost, ?_⟩
  filter_upwards [afin] with a ha
  refine ⟨ha, ?_⟩
  intro s t hbs hst htT
  rcases hst.eq_or_lt with he | hst
  · subst t
    simp
  let w : ℝ → HalvingAction.X := fun q => V (Y a q, q)
  have d (q : ℝ) (hq : q ∈ uIcc s t) : HasDerivAt (Y a) (w q) q := by
    rw [uIcc_of_le hst.le] at hq
    have hbq := hbs.trans_le hq.1
    simpa only [w, V, max_eq_left ((hb a).trans hbq.le)] using
      path a q hbq (hq.2.trans htT)
  have cy : ContinuousOn (Y a) (uIcc s t) :=
    fun q hq => (d q hq).continuousAt.continuousWithinAt
  have cw : ContinuousOn w (uIcc s t) :=
    cV.comp_continuousOn (cy.prodMk continuousOn_id)
  have disp := intervalIntegral.integral_eq_sub_of_hasDerivAt d cw.intervalIntegrable
  have hn : ‖Y a t - Y a s‖ ≤ ∫ q in s..t, ‖w q‖ := by
    rw [← disp]
    simp only [intervalIntegral.integral_of_le hst.le]
    exact norm_integral_le_integral_norm _
  have small : ENNReal.ofReal (∫ q in s..t, ‖w q‖ ^ 2) =
      ∫⁻ q in Ioc s t, W a q := by
    have hi : IntegrableOn (fun q => ‖w q‖ ^ 2) (Ioc s t) :=
      (cw.norm.pow 2).intervalIntegrable.1
    have nn : 0 ≤ᵐ[volume.restrict (Ioc s t)] (fun q => ‖w q‖ ^ 2) :=
      Filter.Eventually.of_forall (fun _ => sq_nonneg _)
    rw [intervalIntegral.integral_of_le hst.le, ofReal_integral_eq_lintegral_ofReal hi nn]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with q hq
    simp only [W, w, if_pos (hbs.trans hq.1)]
  have subI : Ioc s t ⊆ Ioc 0 T :=
    fun _ h => ⟨((hb a).trans_lt hbs).trans h.1, h.2.trans htT⟩
  have cut : (∫⁻ q in Ioc s t, W a q) ≤ K a :=
    lintegral_mono' (Measure.restrict_mono subI le_rfl) le_rfl
  have action := ENNReal.toReal_mono ha.ne (small.trans_le cut)
  rw [ENNReal.toReal_ofReal
    (intervalIntegral.integral_nonneg hst.le (fun _ _ => sq_nonneg _))] at action
  calc
    ‖Y a t - Y a s‖ ^ 2 ≤ (∫ q in s..t, ‖w q‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ (t - s) * ∫ q in s..t, ‖w q‖ ^ 2 :=
      VortexTube.projected_time_action hst cw.norm
    _ ≤ _ := mul_le_mul_of_nonneg_left action (sub_nonneg.mpr hst.le)
```
