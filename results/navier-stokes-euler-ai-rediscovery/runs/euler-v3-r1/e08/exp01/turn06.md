```lean
namespace AncientAxis

abbrev CylSpace := ℂ × ℝ

theorem cylinder_volume {ρ L : ℝ} (hρ : 0 ≤ ρ) (hL : 0 ≤ L) :
    (volume : Measure CylSpace).real
        (Metric.closedBall (0 : ℂ) ρ ×ˢ Icc (-L) L) =
      2 * Real.pi * L * ρ ^ 2 := by
  change (((volume : Measure ℂ).prod (volume : Measure ℝ))
    (Metric.closedBall (0 : ℂ) ρ ×ˢ Icc (-L) L)).toReal = _
  rw [Measure.prod_prod, Complex.volume_closedBall, Real.volume_Icc]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ,
    ENNReal.toReal_ofReal (show 0 ≤ L - -L by linarith)]
  change ρ ^ 2 * Real.pi * (L - -L) = _
  ring

theorem pulled_slice_energy {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {F : Y → CylSpace} (hF : Measurable F) (hdom : Measure.map F μ ≤ volume)
    {W : CylSpace → ℝ} (hW : Measurable W)
    (hi : Integrable (fun x => W x ^ 2)) {E : ℝ} (he : (∫ x, W x ^ 2) ≤ E) :
    Integrable (fun y => W (F y) ^ 2) μ ∧ (∫ y, W (F y) ^ 2 ∂μ) ≤ E := by
  have hm : Measurable (fun x => W x ^ 2) := hW.pow_const 2
  constructor
  · exact (integrable_map_measure hm.aestronglyMeasurable hF.aemeasurable).mp
      (hi.mono_measure hdom)
  · rw [← integral_map hF.aemeasurable (hm.aestronglyMeasurable :
        AEStronglyMeasurable (fun x => W x ^ 2) (Measure.map F μ))]
    exact (integral_mono_measure hdom (Filter.Eventually.of_forall (fun x => sq_nonneg (W x)))
      hi).trans he

theorem axial_displacement_action {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {a b E : ℝ} (hab : a < b)
    {w z : Y → ℝ → ℝ} (hmw : Measurable (Function.uncurry w))
    (hza : Measurable (fun y => z y a)) (hzb : Measurable (fun y => z y b))
    (cw : ∀ y, ContinuousOn (w y) (uIcc a b))
    (hz : ∀ y t, t ∈ uIcc a b → HasDerivAt (z y) (w y t) t)
    (hslice : ∀ t ∈ Icc a b, Integrable (fun y => w y t ^ 2) μ ∧
      (∫ y, w y t ^ 2 ∂μ) ≤ E) :
    Integrable (fun y => (z y b - z y a) ^ 2) μ ∧
      (∫ y, (z y b - z y a) ^ 2 ∂μ) ≤ E * (b - a) ^ 2 := by
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  let f : Y × ℝ → ℝ := fun k => w k.1 k.2 ^ 2
  have hf : Measurable f := hmw.pow_const 2
  have ht : ∀ᵐ t ∂ν, t ∈ Icc a b :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc a b) measurableSet_Ioc).mono
      (fun t h => ⟨h.1.le, h.2⟩)
  have hc : Integrable (fun _t : ℝ => E) ν :=
    integrableOn_const (by simp only [Real.volume_Ioc, ENNReal.ofReal_ne_top, ne_eq, not_false_eq_true])
  have hg : StronglyMeasurable (fun t => ∫ y, f (y,t) ∂μ) :=
    StronglyMeasurable.integral_prod_left (f := fun y t => f (y,t)) hf.stronglyMeasurable
  have he : Integrable (fun t => ∫ y, f (y,t) ∂μ) ν := by
    apply hc.mono' hg.aestronglyMeasurable
    filter_upwards [ht] with t h
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun y => sq_nonneg (w y t)))]
    exact (hslice t h).2
  have hnorm (x : ℝ) : ‖x ^ 2‖ = x ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
  have hp : Integrable f (μ.prod ν) := by
    apply (integrable_prod_iff' hf.aestronglyMeasurable).2
    refine ⟨ht.mono (fun t h => (hslice t h).1), ?_⟩
    simpa only [f, hnorm] using he
  have hmajor (y : Y) : (z y b - z y a) ^ 2 ≤ (b - a) * ∫ t, f (y,t) ∂ν := by
    have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (hz y) (cw y).intervalIntegrable
    simpa only [hft, intervalIntegral.integral_of_le hab.le, f, ν] using
      VortexTube.projected_time_action hab (cw y)
  have hi := hp.integral_prod_left.const_mul (b - a)
  have hzI : Integrable (fun y => (z y b - z y a) ^ 2) μ := by
    apply hi.mono' ((hzb.sub hza).pow_const 2).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro y
    change ‖(z y b - z y a) ^ 2‖ ≤ _
    rw [hnorm]
    exact hmajor y
  have hbnd := integral_mono_ae he hc (ht.mono (fun t h => (hslice t h).2))
  have hconst : (∫ _t : ℝ, E ∂ν) = (b - a) * E := by
    change (∫ _t in Ioc a b, E) = _
    rw [← intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_const, smul_eq_mul]
  refine ⟨hzI, ?_⟩
  calc
    (∫ y, (z y b - z y a) ^ 2 ∂μ) ≤ ∫ y, (b - a) * (∫ t, f (y,t) ∂ν) ∂μ :=
      integral_mono hzI hi hmajor
    _ = (b - a) * ∫ t, (∫ y, f (y,t) ∂μ) ∂ν := by
      rw [integral_const_mul, integral_integral_swap hp]
    _ ≤ (b - a) * ∫ _t : ℝ, E ∂ν := mul_le_mul_of_nonneg_left hbnd (sub_nonneg.mpr hab.le)
    _ = E * (b - a) ^ 2 := by rw [hconst]; ring

theorem ancestor_packet_bound {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsFiniteMeasure μ] {F : Y → CylSpace} (hF : Measurable F)
    (hdom : Measure.map F μ ≤ volume) {q z : Y → ℝ} {d L M δ R σ E : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hM : 0 ≤ M) (hL : d < L) (hd : 0 ≤ d)
    (hq : ∀ᵐ y ∂μ, δ ≤ |q y|) (hω : ∀ᵐ y ∂μ, ‖(F y).1‖ * |q y| ≤ M / R)
    (hz : ∀ᵐ y ∂μ, |z y| ≤ d)
    (hD : Integrable (fun y => ((F y).2 - z y) ^ 2) μ)
    (hact : (∫ y, ((F y).2 - z y) ^ 2 ∂μ) ≤ E * (R - σ) ^ 2) :
    μ.real univ ≤ E * (R - σ) ^ 2 / (L - d) ^ 2 +
      2 * Real.pi * L * (M / (δ * R)) ^ 2 := by
  classical
  let ρ := M / (δ * R)
  have hρ : 0 ≤ ρ := div_nonneg hM (mul_pos hδ hR).le
  let K := Metric.closedBall (0 : ℂ) ρ ×ˢ Icc (-L) L
  have hc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hK : MeasurableSet K := hc.isClosed.measurableSet
  let S := F ⁻¹' K
  have hS : MeasurableSet S := hF hK
  have htube : μ.real S ≤ 2 * Real.pi * L * ρ ^ 2 := by
    have hm : μ (F ⁻¹' K) ≤ volume K := by
      rw [← Measure.map_apply hF hK]
      exact hdom K
    exact (ENNReal.toReal_mono hc.measure_lt_top.ne hm).trans (cylinder_volume hρ (hd.trans hL.le)).le
  let k := ((L - d) ^ 2)⁻¹
  have hpos : 0 < (L - d) ^ 2 := sq_pos_of_pos (sub_pos.mpr hL)
  have hk : 0 ≤ k := inv_nonneg.mpr hpos.le
  let f := S.indicator (fun _ : Y => (1 : ℝ))
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator hS
  have hmaj : ∀ᵐ y ∂μ, (1 : ℝ) ≤ k * ((F y).2 - z y) ^ 2 + f y := by
    filter_upwards [hq, hω, hz] with y hyq hyω hyz
    by_cases hy : y ∈ S
    · simp only [f, indicator_of_mem hy]
      linarith only [mul_nonneg hk (sq_nonneg ((F y).2 - z y))]
    · simp only [f, indicator_of_notMem hy, add_zero]
      have hr : ‖(F y).1‖ ≤ ρ := by
        apply (le_div_iff₀ (mul_pos hδ hR)).2
        rw [← mul_assoc]
        exact (le_div_iff₀ hR).mp
          ((mul_le_mul_of_nonneg_left hyq (norm_nonneg _)).trans hyω)
      have hout : L < |(F y).2| := by
        by_contra! h
        exact hy ⟨by simpa using hr, abs_le.mp h⟩
      have ht : |(F y).2| ≤ |(F y).2 - z y| + |z y| := by
        simpa using abs_add_le ((F y).2 - z y) (z y)
      have hlen : L - d ≤ |(F y).2 - z y| := by linarith only [ht, hyz, hout]
      have hsq := pow_le_pow_left₀ (sub_pos.mpr hL).le hlen 2
      rw [sq_abs] at hsq
      have h := (le_div_iff₀ hpos).2 (by simpa using hsq :
        1 * (L - d) ^ 2 ≤ ((F y).2 - z y) ^ 2)
      simpa only [k, div_eq_mul_inv, mul_comm] using h
  have hi := integral_mono_ae (μ := μ) (integrable_const (1 : ℝ))
    ((hD.const_mul k).add hf) hmaj
  change (∫ _y : Y, (1 : ℝ) ∂μ) ≤ ∫ y, k * ((F y).2 - z y) ^ 2 + f y ∂μ at hi
  have hfi : (∫ y, f y ∂μ) = μ.real S := by simp [f, integral_indicator hS]
  rw [integral_add (hD.const_mul k) hf, integral_const_mul, hfi] at hi
  simp only [integral_const, smul_eq_mul, mul_one] at hi
  calc
    μ.real univ ≤ k * (∫ y, ((F y).2 - z y) ^ 2 ∂μ) + μ.real S := hi
    _ ≤ k * (E * (R - σ) ^ 2) + 2 * Real.pi * L * ρ ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hact hk) htube
    _ = _ := by simp only [k, ρ, div_eq_mul_inv]; ring

theorem mass_zero_of_ancestor_bounds {m d σ E C : ℝ}
    (hm : 0 ≤ m) (hd : 0 ≤ d) (hσ : 0 ≤ σ) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (h : ∀ R > σ, ∀ L > d,
      m ≤ E * (R - σ) ^ 2 / (L - d) ^ 2 + C * L / R ^ 2) :
    m = 0 := by
  apply le_antisymm _ hm
  by_contra! hpos
  obtain ⟨q, hq⟩ := exists_gt (max (max 1 σ) ((E + C * (d + 1)) / m))
  have hq' := (le_max_left _ _).trans_lt hq
  have hq1 : 1 < q := (le_max_left _ _).trans_lt hq'
  have hqσ : σ < q := (le_max_right _ _).trans_lt hq'
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hlarge : E + C * (d + 1) < q * m :=
    (div_lt_iff₀ hpos).mp ((le_max_right _ _).trans_lt hq)
  have hq2 : q ≤ q ^ 2 := by
    nlinarith only [mul_nonneg hq0.le (sub_nonneg.mpr hq1.le)]
  have hq3 : q ≤ q ^ 3 := by
    nlinarith only [hq2, mul_le_mul_of_nonneg_left hq2 hq0.le]
  have hq4 : 1 ≤ q ^ 4 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hq1.le 4
  have hR : σ < q ^ 3 := hqσ.trans_le hq3
  have hL : d < d + q ^ 4 := lt_add_of_pos_right _ (pow_pos hq0 4)
  have hb := h (q ^ 3) hR (d + q ^ 4) hL
  rw [show d + q ^ 4 - d = q ^ 4 by ring] at hb
  have hs : (q ^ 3 - σ) ^ 2 ≤ (q ^ 3) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hR.le) (sub_le_self _ hσ) 2
  have hlen : d + q ^ 4 ≤ (d + 1) * q ^ 4 := by
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr hq4)]
  have hbound : m ≤ (E + C * (d + 1)) / q ^ 2 := calc
    m ≤ _ := hb
    _ ≤ E * (q ^ 3) ^ 2 / (q ^ 4) ^ 2 +
        C * ((d + 1) * q ^ 4) / (q ^ 3) ^ 2 :=
      add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hE) (sq_nonneg _))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hC) (sq_nonneg _))
    _ = _ := by field_simp [hq0.ne'] <;> ring
  have hend := (le_div_iff₀ (sq_pos_of_pos hq0)).mp hbound
  linarith only [hend, hlarge, mul_le_mul_of_nonneg_left hq2 hm]

theorem no_ancient_packet {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsFiniteMeasure μ] {σ d E M δ : ℝ}
    (hσ : 0 < σ) (hd : 0 ≤ d) (hE : 0 ≤ E) (hM : 0 ≤ M) (hδ : 0 < δ)
    (F : ℝ → Y → CylSpace) (W : ℝ → CylSpace → ℝ) (q : Y → ℝ)
    (hF : ∀ t ≥ σ, Measurable (F t))
    (hdom : ∀ t ≥ σ, Measure.map (F t) μ ≤ volume)
    (hW : ∀ t ≥ σ, Measurable (W t))
    (henergy : ∀ t ≥ σ, Integrable (fun x => W t x ^ 2) ∧ (∫ x, W t x ^ 2) ≤ E)
    (hmw : Measurable (fun k : Y × ℝ => W k.2 (F k.2 k.1)))
    (cw : ∀ y, ContinuousOn (fun t => W t (F t y)) (Ici σ))
    (hv : ∀ y t, σ ≤ t → HasDerivAt (fun s => (F s y).2) (W t (F t y)) t)
    (hq : ∀ᵐ y ∂μ, δ ≤ |q y|) (hz : ∀ᵐ y ∂μ, |(F σ y).2| ≤ d)
    (hω : ∀ R > σ, ∀ᵐ y ∂μ, ‖(F R y).1‖ * |q y| ≤ M / R) :
    μ.real univ = 0 := by
  apply mass_zero_of_ancestor_bounds (C := 2 * Real.pi * (M / δ) ^ 2)
    ENNReal.toReal_nonneg hd hσ.le hE (by positivity)
  intro R hR L hL
  have hsub : uIcc σ R ⊆ Ici σ := by
    rw [uIcc_of_le hR.le]
    exact fun _ ht => ht.1
  have ha := axial_displacement_action μ hR
    (w := fun y t => W t (F t y)) (z := fun y t => (F t y).2)
    hmw (hF σ le_rfl).snd (hF R hR.le).snd
    (fun y => (cw y).mono hsub) (fun y t ht => hv y t (hsub ht))
    (fun t ht => pulled_slice_energy (hF t ht.1) (hdom t ht.1)
      (hW t ht.1) (henergy t ht.1).1 (henergy t ht.1).2)
  have hb := ancestor_packet_bound μ (hF R hR.le) (hdom R hR.le)
    hδ (hσ.trans hR) hM hL hd hq (hω R hR) hz ha.1 ha.2
  calc
    μ.real univ ≤ _ := hb
    _ = _ := by ring_nf

end AncientAxis
```
