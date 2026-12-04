```lean
theorem EulerGlobalSol.backward_path_action
    {u₀ : HalvingAction.X → HalvingAction.X}
    {v : HalvingAction.X → ℝ → HalvingAction.X}
    {p : HalvingAction.X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {T : ℝ} (hT : 0 < T)
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [SFinite μ]
    (X : A → ℝ → HalvingAction.X) (τ : A → ℝ)
    (mX : Measurable (Function.uncurry X)) (mτ : Measurable τ)
    (hτ : ∀ a, 0 ≤ τ a)
    (hpush : ∀ t ∈ Ioc 0 T,
      Measure.map (fun a => X a t) (μ.restrict {a | τ a < t}) ≤ volume)
    (hpath : ∀ a t, t ∈ Ioc (τ a) T → HasDerivAt (X a) (v (X a t) t) t) :
    ∀ᵐ a ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, τ a < s → s ≤ t → t ≤ T →
      ‖X a t - X a s‖ ^ 2 ≤ (t - s) * C := by
  classical
  obtain ⟨E, hE⟩ := HalvingAction.euler_energy_charge hs
  let k : HalvingAction.X × ℝ → ENNReal :=
    fun z => ENNReal.ofReal (‖v z.1 (max z.2 0)‖ ^ 2)
  have cvClamp : Continuous (fun z : HalvingAction.X × ℝ => v z.1 (max z.2 0)) := by
    let L : HalvingAction.X × ℝ → HalvingAction.X × ℝ := fun z => (z.1, max z.2 0)
    have cL : Continuous L := continuous_fst.prodMk (continuous_snd.max continuous_const)
    have hL : MapsTo L univ (univ ×ˢ Ici (0 : ℝ)) :=
      fun z _ => ⟨mem_univ _, le_max_right _ _⟩
    exact continuousOn_univ.mp (hs.v_smooth.continuousOn.comp cL.continuousOn hL)
  have mk : Measurable k :=
    (ENNReal.continuous_ofReal.comp (cvClamp.norm.pow 2)).measurable
  let K : A × ℝ → ENNReal :=
    {z : A × ℝ | τ z.1 < z.2}.indicator (fun z => k (X z.1 z.2, z.2))
  have mpair : Measurable (fun z : A × ℝ => (Function.uncurry X z, z.2)) := by
    first | exact mX.prodMk measurable_snd | fun_prop
  have mK : Measurable K :=
    (mk.comp mpair).indicator (measurableSet_lt (mτ.comp measurable_fst) measurable_snd)
  have slice (t : ℝ) (ht : t ∈ Ioc 0 T) :
      (∫⁻ a, K (a,t) ∂μ) ≤ ENNReal.ofReal E := by
    let f := fun x : HalvingAction.X => k (x,t)
    have mf : Measurable f := mk.comp (by fun_prop : Measurable (fun x : HalvingAction.X => (x,t)))
    have mx : Measurable (fun a => X a t) :=
      mX.comp (by fun_prop : Measurable (fun a : A => (a,t)))
    have ml : MeasurableSet {a : A | τ a < t} := measurableSet_lt mτ measurable_const
    have hind : (fun a => K (a,t)) =
        {a : A | τ a < t}.indicator (fun b => f (X b t)) := by
      first
      | rfl
      | funext a
        by_cases ha : τ a < t <;> simp [K, f, Set.indicator, ha]
    rw [hind, lintegral_indicator ml]
    calc
      _ = ∫⁻ x, f x ∂(Measure.map (fun a => X a t) (μ.restrict {a | τ a < t})) :=
        (lintegral_map mf mx).symm
      _ ≤ ∫⁻ x, f x := lintegral_mono' (hpush t ht) le_rfl
      _ ≤ _ := by simpa only [f, k, max_eq_left ht.1.le] using hE t ht.1.le
  have hfin : (∫⁻ a, ∫⁻ t in Ioc 0 T, K (a,t) ∂volume ∂μ) < ⊤ := by
    calc
      _ = ∫⁻ t in Ioc 0 T, ∫⁻ a, K (a,t) ∂μ :=
        lintegral_lintegral_swap (f := fun a t => K (a,t)) mK.aemeasurable
      _ ≤ ∫⁻ _t in Ioc 0 T, ENNReal.ofReal E := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
        exact slice t ht
      _ = ENNReal.ofReal E * ENNReal.ofReal T := by simp [Real.volume_Ioc]
      _ < ⊤ := by
        first | exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top | finiteness
  have mm : Measurable (fun a => ∫⁻ t in Ioc 0 T, K (a,t)) := by
    first | exact mK.lintegral_prod_right' | exact mK.lintegral_prod_right | fun_prop
  have hfinite : ∀ᵐ a ∂μ, (∫⁻ t in Ioc 0 T, K (a,t)) < ⊤ := by
    first
    | exact ae_lt_top' mm.aemeasurable hfin.ne
    | exact ae_lt_top mm hfin.ne
    | exact ae_lt_top' mm.aemeasurable hfin
    | exact ae_lt_top mm hfin
    | exact?
  filter_upwards [hfinite] with a ha
  refine ⟨(∫⁻ t in Ioc 0 T, K (a,t)).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro s t hstart hst hend
  rcases hst.eq_or_lt with he | hlt
  · subst t
    simp
  have hs₀ := (hτ a).trans hstart.le
  have live (q : ℝ) (hq : q ∈ uIcc s t) : q ∈ Ioc (τ a) T := by
    rw [uIcc_of_le hst] at hq
    exact ⟨hstart.trans_le hq.1, hq.2.trans hend⟩
  have cx : ContinuousOn (X a) (uIcc s t) :=
    fun q hq => (hpath a q (live q hq)).continuousAt.continuousWithinAt
  have cv : ContinuousOn (fun q => v (X a q) q) (uIcc s t) :=
    hs.v_smooth.continuousOn.comp (cx.prodMk continuousOn_id)
      (fun q hq => ⟨mem_univ _, (hτ a).trans (live q hq).1.le⟩)
  have hd : (∫ q in s..t, v (X a q) q) = X a t - X a s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := X a)
      (fun q hq => hpath a q (live q hq)) cv.intervalIntegrable
  have hn : ‖X a t - X a s‖ ≤ ∫ q in s..t, ‖v (X a q) q‖ := by
    rw [← hd]
    simp only [intervalIntegral.integral_of_le hst]
    exact norm_integral_le_integral_norm _
  have hi : IntervalIntegrable (fun q => ‖v (X a q) q‖ ^ 2) volume s t :=
    (cv.norm.pow 2).intervalIntegrable
  have hcharge : ENNReal.ofReal (∫ q in s..t, ‖v (X a q) q‖ ^ 2) ≤
      ∫⁻ q in Ioc 0 T, K (a,q) := by
    rw [intervalIntegral.integral_of_le hst, ofReal_integral_eq_lintegral_ofReal hi.1
      (Filter.Eventually.of_forall (fun q => sq_nonneg (‖v (X a q) q‖)))]
    calc
      _ = ∫⁻ q in Ioc s t, K (a,q) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with q hq
        have hmem : (a,q) ∈ {z : A × ℝ | τ z.1 < z.2} := hstart.trans hq.1
        simp only [K, Set.indicator_of_mem hmem, k, max_eq_left (hs₀.trans hq.1.le)]
      _ ≤ _ := by
        first
        | exact lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc hs₀ hend) le_rfl) le_rfl
        | exact lintegral_mono_set (Ioc_subset_Ioc hs₀ hend)
  have nn : 0 ≤ ∫ q in s..t, ‖v (X a q) q‖ ^ 2 :=
    intervalIntegral.integral_nonneg hst (fun _ _ => sq_nonneg _)
  have hbound := ENNReal.toReal_mono ha.ne hcharge
  rw [ENNReal.toReal_ofReal nn] at hbound
  calc
    _ ≤ (∫ q in s..t, ‖v (X a q) q‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ (t - s) * ∫ q in s..t, ‖v (X a q) q‖ ^ 2 :=
      VortexTube.projected_time_action hlt cv.norm
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hst)
```
