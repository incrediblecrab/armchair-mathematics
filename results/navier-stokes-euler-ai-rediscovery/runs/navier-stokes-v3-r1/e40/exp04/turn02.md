```lean
open MeasureTheory Set Filter
open scoped ENNReal Topology

abbrev ProfileX := EuclideanSpace ℝ (Fin 3)
abbrev ProfileZ := ProfileX × ℝ

noncomputable def profilePull (r : ℝ) : ProfileZ → ProfileZ :=
  Prod.map (fun x : ProfileX => r⁻¹ • x) (fun t : ℝ => (r ^ 2)⁻¹ • t)

theorem profile_map_inverse_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {a : ℝ} (ha : 0 < a) :
    Measure.map (fun x : E => a⁻¹ • x) μ =
      ENNReal.ofReal (a ^ Module.finrank ℝ E) • μ := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.addHaar_preimage_smul μ (inv_ne_zero ha.ne') s, Measure.smul_apply]
  simp [inv_pow, abs_of_nonneg (pow_nonneg ha.le _), smul_eq_mul]

theorem profile_map_volume {r : ℝ} (hr : 0 < r) :
    Measure.map (profilePull r) volume = ENNReal.ofReal (r ^ 5) • volume := by
  let μ : Measure ProfileX := volume
  let η : Measure ℝ := volume
  have hx : Measure.map (fun x : ProfileX => r⁻¹ • x) μ =
      ENNReal.ofReal (r ^ 3) • μ := by
    simpa [ProfileX, μ] using profile_map_inverse_smul (volume : Measure ProfileX) hr
  have ht : Measure.map (fun t : ℝ => (r ^ 2)⁻¹ • t) η =
      ENNReal.ofReal (r ^ 2) • η := by
    simpa [η] using profile_map_inverse_smul (volume : Measure ℝ) (sq_pos_of_pos hr)
  have hL (a b : ℝ≥0∞) : (a • μ).prod (b • η) = a • μ.prod (b • η) := by
    first | apply Measure.smul_prod | apply Measure.prod_smul_left | exact?
  have hR (b : ℝ≥0∞) : μ.prod (b • η) = b • μ.prod η := by
    first | apply Measure.prod_smul | apply Measure.prod_smul_right | exact?
  have mx : Measurable (fun x : ProfileX => r⁻¹ • x) := by fun_prop
  have mt : Measurable (fun t : ℝ => (r ^ 2)⁻¹ • t) := by fun_prop
  change Measure.map (Prod.map _ _) (μ.prod η) = _ • μ.prod η
  rw [← Measure.map_prod_map μ η mx mt, hx, ht, hL, hR, smul_smul,
    ← ENNReal.ofReal_mul (show 0 ≤ r ^ 3 by positivity),
    show r ^ 3 * r ^ 2 = r ^ 5 by ring]

theorem profile_pull_integral {r : ℝ} (hr : 0 < r) {g : ProfileZ → ℝ}
    (hg : StronglyMeasurable g) :
    (∫ z, g (profilePull r z)) = r ^ 5 * ∫ z, g z := by
  have hm : Measurable (profilePull r) := by unfold profilePull; fun_prop
  rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable, profile_map_volume hr,
    integral_smul_measure]
  simp [ENNReal.toReal_ofReal (show 0 ≤ r ^ 5 by positivity), smul_eq_mul]

theorem profile_integral_cut_vanish {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {l : Filter ι} [l.IsCountablyGenerated] {g : Ω → ℝ} (hg : Integrable g μ)
    {S : ι → Set Ω} (hm : ∀ i, MeasurableSet (S i))
    (he : ∀ x, ∀ᶠ i in l, x ∉ S i) :
    Tendsto (fun i => ∫ x, (S i).indicator g x ∂μ) l (𝓝 0) := by
  have hz : (∫ _ : Ω, (0 : ℝ) ∂μ) = 0 := by simp
  rw [← hz]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
  · exact .of_forall fun i => (hg.indicator (hm i)).aestronglyMeasurable
  · refine .of_forall fun i => .of_forall fun x => ?_
    by_cases hx : x ∈ S i <;> simp [hx]
  · exact hg.norm
  · refine .of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [he x] with i hi
    simp [hi]

theorem profile_time_tails {g : ProfileZ → ℝ} (hg : Integrable g) :
    Tendsto (fun a : ℝ => ∫ z, ({w : ProfileZ | 0 < w.2 ∧ w.2 ≤ a}).indicator g z)
        (𝓝 0) (𝓝 0) ∧
    Tendsto (fun a : ℝ => ∫ z, ({w : ProfileZ | a < w.2}).indicator g z)
        atTop (𝓝 0) := by
  constructor
  · apply profile_integral_cut_vanish hg
    · intro a
      exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    · intro z
      by_cases hz : 0 < z.2
      · filter_upwards [gt_mem_nhds hz] with a ha
        exact fun h => (not_le_of_gt ha) h.2
      · exact .of_forall fun a h => hz h.1
  · apply profile_integral_cut_vanish hg
    · intro a
      exact measurableSet_lt measurable_const measurable_snd
    · intro z
      filter_upwards [eventually_ge_atTop z.2] with a ha
      exact not_lt_of_ge ha

#check MeasureTheory.integral_mul_le_Lp_mul_Lq
#check MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
#check MeasureTheory.integral_add_compl
#check MeasureTheory.integral_indicator
#check tendsto_inv_atTop_zero
#check Real.rpow_mul
```
