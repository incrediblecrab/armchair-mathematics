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
    Measure.addHaar_preimage_smul μ (inv_ne_zero ha.ne') s, smul_apply]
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
  have mx : Measurable (fun x : ProfileX => r⁻¹ • x) := by fun_prop
  have mt : Measurable (fun t : ℝ => (r ^ 2)⁻¹ • t) := by fun_prop
  change Measure.map (Prod.map _ _) (μ.prod η) = _ • μ.prod η
  rw [← Measure.map_prod_map μ η mx mt, hx, ht, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (show 0 ≤ r ^ 3 by positivity),
    show r ^ 3 * r ^ 2 = r ^ 5 by ring]

noncomputable def profileMass (r : ℝ) (g : ProfileZ → ℝ) (z : ProfileZ) : ℝ :=
  (r ^ 5)⁻¹ * g (profilePull r z)

theorem profile_integral_mass {r : ℝ} (hr : 0 < r) {g : ProfileZ → ℝ}
    (hg : StronglyMeasurable g) :
    (∫ z, profileMass r g z) = ∫ z, g z := by
  have hm : Measurable (profilePull r) := by unfold profilePull; fun_prop
  simp only [profileMass, integral_const_mul]
  rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable, profile_map_volume hr,
    integral_smul_measure]
  simp [ENNReal.toReal_ofReal (show 0 ≤ r ^ 5 by positivity), smul_eq_mul, hr.ne']

theorem profile_mass_integrable {r : ℝ} (hr : 0 < r) {h : ProfileZ → ℝ}
    (hh : Integrable h) (hm : StronglyMeasurable h) : Integrable (profileMass r h) := by
  have hm' : Measurable (profilePull r) := by unfold profilePull; fun_prop
  have hmapped : Integrable h (Measure.map (profilePull r) volume) := by
    rw [profile_map_volume hr]
    exact hh.smul_measure ENNReal.ofReal_ne_top
  exact ((integrable_map_measure hm.aestronglyMeasurable hm'.aemeasurable).mp hmapped).const_mul _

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

def profileEarly (a : ℝ) : Set ProfileZ := {z | 0 < z.2 ∧ z.2 ≤ a}
def profileLate (a : ℝ) : Set ProfileZ := {z | a < z.2}

theorem profileEarly_meas (a : ℝ) : MeasurableSet (profileEarly a) := by
  exact (measurableSet_lt (measurable_const (a := (0 : ℝ)))
    (measurable_snd : Measurable (Prod.snd : ProfileZ → ℝ))).inter
      (measurableSet_le measurable_snd (measurable_const (a := a)))

theorem profileLate_meas (a : ℝ) : MeasurableSet (profileLate a) := by
  exact measurableSet_lt (measurable_const (a := a))
    (measurable_snd : Measurable (Prod.snd : ProfileZ → ℝ))

theorem profile_time_tails {g : ProfileZ → ℝ} (hg : Integrable g) :
    Tendsto (fun a : ℝ => ∫ z, (profileEarly a).indicator g z) (𝓝 0) (𝓝 0) ∧
    Tendsto (fun a : ℝ => ∫ z, (profileLate a).indicator g z) atTop (𝓝 0) := by
  constructor
  · apply profile_integral_cut_vanish hg profileEarly_meas
    intro z
    by_cases hz : 0 < z.2
    · filter_upwards [gt_mem_nhds hz] with a ha
      exact fun h => (not_le_of_gt ha) h.2
    · exact .of_forall fun a h => hz h.1
  · apply profile_integral_cut_vanish hg profileLate_meas
    intro z
    filter_upwards [eventually_ge_atTop z.2] with a ha
    exact not_lt_of_ge ha

theorem profile_pull_early {r : ℝ} (hr : 0 < r) (z : ProfileZ) :
    profilePull r z ∈ profileEarly r⁻¹ ↔ z ∈ profileEarly r := by
  change 0 < (r^2)⁻¹ * z.2 ∧ (r^2)⁻¹ * z.2 ≤ r⁻¹ ↔ 0 < z.2 ∧ z.2 ≤ r
  have h : (r ^ 2)⁻¹ * z.2 ≤ r⁻¹ ↔ z.2 ≤ r := by
    rw [← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hr)]
    field_simp [hr.ne']
  rw [h, mul_pos_iff_of_pos_left (inv_pos.mpr (sq_pos_of_pos hr))]

theorem profile_early_scaled {r : ℝ} (hr : 0 < r) {g : ProfileZ → ℝ}
    (hg : StronglyMeasurable g) :
    (∫ z, (profileEarly r).indicator (profileMass r g) z) =
      ∫ z, (profileEarly r⁻¹).indicator g z := by
  rw [← profile_integral_mass hr (hg.indicator (profileEarly_meas r⁻¹))]
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  by_cases hz : z ∈ profileEarly r <;>
    simp [profileMass, hz, profile_pull_early hr]

theorem profile_overlap {g h : ProfileZ → ℝ}
    (hg : Integrable g) (hh : Integrable h) (hm : StronglyMeasurable h)
    (hgn : ∀ z, 0 ≤ g z) (hhn : ∀ z, 0 ≤ h z)
    (hgz : ∀ z : ProfileZ, z.2 ≤ 0 → g z = 0) :
    Tendsto (fun r => ∫ z, min (g z) (profileMass r h z)) atTop (𝓝 0) := by
  have lim := (profile_time_tails hg).2.add
    ((profile_time_tails hh).1.comp tendsto_inv_atTop_zero)
  apply squeeze_zero' _ _ (by simpa only [zero_add, Function.comp_apply] using lim)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact integral_nonneg fun z =>
      le_min (hgn z) (mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (hhn _))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [← profile_early_scaled hr hm]
    have hpos (z : ProfileZ) : 0 ≤ profileMass r h z :=
      mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (hhn _)
    have hpt (z : ProfileZ) : min (g z) (profileMass r h z) ≤
        (profileLate r).indicator g z + (profileEarly r).indicator (profileMass r h) z := by
      by_cases hl : r < z.2
      · simp [profileLate, profileEarly, hl, not_le.mpr hl]
      · by_cases hp : 0 < z.2
        · simp [profileLate, profileEarly, hl, hp, le_of_not_gt hl]
        · simp [profileLate, profileEarly, hl, hp, hgz z (le_of_not_gt hp), hpos z]
    have hi := profile_mass_integrable hr hh hm
    have hsum := (hg.indicator (profileLate_meas r)).add (hi.indicator (profileEarly_meas r))
    rw [← integral_add (hg.indicator (profileLate_meas r)) (hi.indicator (profileEarly_meas r))]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => le_min (hgn z) (hpos z))
      hsum (Filter.Eventually.of_forall hpt)

theorem profile_hellinger_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g h : Ω → ℝ} (hg : Integrable g μ) (hh : Integrable h μ)
    (hgn : ∀ x, 0 ≤ g x) (hhn : ∀ x, 0 ≤ h x) :
    (∫ x, Real.sqrt (g x * h x) ∂μ) ≤
      Real.sqrt (∫ x, min (g x) (h x) ∂μ) *
      Real.sqrt ((∫ x, g x ∂μ) + ∫ x, h x ∂μ) := by
  let m := fun x => min (g x) (h x)
  let M := fun x => max (g x) (h x)
  have hmn (x) : 0 ≤ m x := le_min (hgn x) (hhn x)
  have hMn (x) : 0 ≤ M x := (hgn x).trans (le_max_left _ _)
  have hMb (x) : M x ≤ g x + h x :=
    max_le (le_add_of_nonneg_right (hhn x)) (le_add_of_nonneg_left (hgn x))
  have hm : Integrable m μ := by
    apply hg.mono'
    · first
      | exact (hg.1.aemeasurable.min hh.1.aemeasurable).aestronglyMeasurable
      | exact hg.1.inf hh.1
      | exact (continuous_fst.min continuous_snd).comp_aestronglyMeasurable (hg.1.prodMk hh.1)
    · exact .of_forall fun x => (Real.norm_of_nonneg (hmn x)) ▸ min_le_left _ _
  have hM : Integrable M μ := by
    apply (hg.add hh).mono'
    · first
      | exact (hg.1.aemeasurable.max hh.1.aemeasurable).aestronglyMeasurable
      | exact hg.1.sup hh.1
      | exact (continuous_fst.max continuous_snd).comp_aestronglyMeasurable (hg.1.prodMk hh.1)
    · exact .of_forall fun x => by simpa only [Real.norm_of_nonneg (hMn x)] using hMb x
  have hL {u : Ω → ℝ} (hu : Integrable u μ) (hn : ∀ x, 0 ≤ u x) :
      MemLp (fun x => Real.sqrt (u x)) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    apply (memLp_two_iff_integrable_sq_norm
      (Real.continuous_sqrt.comp_aestronglyMeasurable hu.aestronglyMeasurable)).2
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hn _), Function.comp_apply] using hu
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ)) (by constructor <;> norm_num)
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (m x))
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (M x))
    (hL hm hmn) (hL hM hMn)
  simp only [Real.rpow_two, Real.sq_sqrt (hmn _), Real.sq_sqrt (hMn _),
    ← Real.sqrt_eq_rpow] at hCS
  have hid (x : Ω) : Real.sqrt (g x * h x) = Real.sqrt (m x) * Real.sqrt (M x) := by
    rw [← Real.sqrt_mul (hmn x)]
    rcases le_total (g x) (h x) with ha | ha <;> simp [m, M, ha, mul_comm]
  simp_rw [hid]
  apply hCS.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  rw [← integral_add hg hh]
  exact integral_mono hM (hg.add hh) hMb

theorem profile_affinity {g h : ProfileZ → ℝ}
    (hg : Integrable g) (hh : Integrable h) (hm : StronglyMeasurable h)
    (hgn : ∀ z, 0 ≤ g z) (hhn : ∀ z, 0 ≤ h z)
    (hgz : ∀ z : ProfileZ, z.2 ≤ 0 → g z = 0) :
    Tendsto (fun r => ∫ z, Real.sqrt (g z * profileMass r h z)) atTop (𝓝 0) := by
  have hlim := (Real.continuous_sqrt.continuousAt.tendsto.comp
    (profile_overlap hg hh hm hgn hhn hgz)).mul_const (Real.sqrt ((∫ z, g z) + ∫ z, h z))
  apply squeeze_zero' (.of_forall fun r => integral_nonneg fun z => Real.sqrt_nonneg _) _
    (by simpa only [Function.comp_apply, Real.sqrt_zero, zero_mul] using hlim)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hpos (z : ProfileZ) : 0 ≤ profileMass r h z :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (hhn _)
  simpa only [profile_integral_mass hr hm] using
    profile_hellinger_le hg (profile_mass_integrable hr hh hm) hgn hpos

noncomputable def profileField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k r : ℝ) (u : ProfileZ → E) (z : ProfileZ) : E :=
  (r ^ k)⁻¹ • u (profilePull r z)

theorem profile_field_density {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k p r : ℝ} (hr : 0 < r) (hk : k*p = 5) (u : ProfileZ → E) (z : ProfileZ) :
    ‖profileField k r u z‖ ^ p = profileMass r (fun y => ‖u y‖ ^ p) z := by
  unfold profileField profileMass
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hr.le k)),
    Real.mul_rpow (inv_nonneg.mpr (Real.rpow_nonneg hr.le k)) (norm_nonneg _),
    Real.inv_rpow (Real.rpow_nonneg hr.le k), ← Real.rpow_mul hr.le, hk, Real.rpow_ofNat]

theorem profile_cross_moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k p : ℝ} (hp : 0 < p) (hk : k*p = 5) {u v : ProfileZ → E}
    (hu : Integrable fun z => ‖u z‖ ^ p) (hv : Integrable fun z => ‖v z‖ ^ p)
    (hm : StronglyMeasurable fun z => ‖v z‖ ^ p)
    (hz : ∀ z : ProfileZ, z.2 ≤ 0 → u z = 0) :
    Tendsto (fun r => ∫ z, (‖u z‖ * ‖profileField k r v z‖) ^ (p/2)) atTop (𝓝 0) := by
  have hl := profile_affinity hu hv hm (fun z => Real.rpow_nonneg (norm_nonneg _) _)
    (fun z => Real.rpow_nonneg (norm_nonneg _) _)
    (fun z h => by simp [hz z h, Real.zero_rpow hp.ne'])
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  rw [← profile_field_density hr hk, ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  congr 1 <;> ring
```
