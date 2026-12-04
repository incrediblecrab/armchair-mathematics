```lean
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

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
    · exact (hg.1.aemeasurable.min hh.1.aemeasurable).aestronglyMeasurable
    · refine .of_forall fun x => ?_
      change ‖m x‖ ≤ g x
      rw [Real.norm_of_nonneg (hmn x)]
      exact min_le_left _ _
  have hM : Integrable M μ := by
    apply (hg.add hh).mono'
    · exact (hg.1.aemeasurable.max hh.1.aemeasurable).aestronglyMeasurable
    · refine .of_forall fun x => ?_
      change ‖M x‖ ≤ g x + h x
      rw [Real.norm_of_nonneg (hMn x)]
      exact hMb x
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

theorem profile_field_affinity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k p : ℝ} (hp : 0 < p) (hk : k*p = 5) {u v : ProfileZ → E}
    (hu : Integrable fun z => ‖u z‖ ^ p) (hv : Integrable fun z => ‖v z‖ ^ p)
    (hm : StronglyMeasurable fun z => ‖v z‖ ^ p)
    (hz : ∀ z : ProfileZ, z.2 ≤ 0 → u z = 0) :
    Tendsto (fun r => ∫ z, Real.sqrt (‖u z‖ ^ p * ‖profileField k r v z‖ ^ p))
      atTop (𝓝 0) := by
  have hl := profile_affinity hu hv hm (fun z => Real.rpow_nonneg (norm_nonneg _) _)
    (fun z => Real.rpow_nonneg (norm_nonneg _) _)
    (fun z h => by simp [hz z h, Real.zero_rpow hp.ne'])
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  apply integral_congr_ae
  refine .of_forall fun z => ?_
  change Real.sqrt (‖u z‖ ^ p * profileMass r (fun y => ‖v y‖ ^ p) z) =
    Real.sqrt (‖u z‖ ^ p * ‖profileField k r v z‖ ^ p)
  rw [profile_field_density hr hk v z]

theorem profile_cross_moment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k p : ℝ} (hp : 0 < p) (hk : k*p = 5) {u v : ProfileZ → E}
    (hu : Integrable fun z => ‖u z‖ ^ p) (hv : Integrable fun z => ‖v z‖ ^ p)
    (hm : StronglyMeasurable fun z => ‖v z‖ ^ p)
    (hz : ∀ z : ProfileZ, z.2 ≤ 0 → u z = 0) :
    Tendsto (fun r => ∫ z, (‖u z‖ * ‖profileField k r v z‖) ^ (p/2)) atTop (𝓝 0) := by
  apply (profile_field_affinity hp hk hu hv hm hz).congr'
  refine .of_forall fun r => integral_congr_ae (.of_forall fun z => ?_)
  change Real.sqrt (‖u z‖ ^ p * ‖profileField k r v z‖ ^ p) =
    (‖u z‖ * ‖profileField k r v z‖) ^ (p/2)
  rw [← Real.mul_rpow (norm_nonneg (u z)) (norm_nonneg (profileField k r v z)),
    Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  congr 1 <;> ring

theorem profile_velocity_tensor_limit {u v : ProfileZ → ProfileX}
    (hu : Integrable fun z => ‖u z‖ ^ (5 : ℝ)) (hv : Integrable fun z => ‖v z‖ ^ (5 : ℝ))
    (hm : StronglyMeasurable fun z => ‖v z‖ ^ (5 : ℝ))
    (hz : ∀ z : ProfileZ, z.2 ≤ 0 → u z = 0) :
    Tendsto (fun r => (∫ z, (‖u z‖ * ‖profileField 1 r v z‖) ^ (5/2 : ℝ)) ^ (2/5 : ℝ))
      atTop (𝓝 0) := by
  have ht := profile_cross_moment (k := 1) (p := 5) (by norm_num) (by norm_num) hu hv hm hz
  have hc : Continuous (fun x : ℝ => x ^ (2/5 : ℝ)) := by fun_prop (disch := norm_num)
  simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (2/5 : ℝ) ≠ 0)] using
    (hc.tendsto 0).comp ht

theorem profile_rpow_small_base {x a b : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : 0 < a) (hab : a ≤ b) : x ^ b ≤ x ^ a := by
  rcases hx.eq_or_lt with he | he
  · rw [← he, Real.zero_rpow ha.ne', Real.zero_rpow (ha.trans_le hab).ne']
  · exact Real.rpow_le_rpow_of_exponent_ge he hx' hab

theorem profile_unit_defect {s w p : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hw : 1 - s ≤ w) (hw' : w ≤ 1 + s) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    |w ^ p - 1 - s ^ p| ≤ 3 * s ^ (p / 2) := by
  have hw0 : 0 ≤ w := by linarith
  have hu : w ^ p ≤ (1+s)^2 := calc
    _ ≤ (1+s)^p := Real.rpow_le_rpow hw0 hw' (by linarith)
    _ ≤ (1+s)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hp'
    _ = _ := Real.rpow_two _
  have hl : (1-s)^2 ≤ w^p := calc
    _ = (1-s)^(2 : ℝ) := (Real.rpow_two _).symm
    _ ≤ (1-s)^p := profile_rpow_small_base (by linarith) (by linarith) (by linarith) hp'
    _ ≤ _ := Real.rpow_le_rpow (by linarith) hw (by linarith)
  have hsp : s^p ≤ s := by
    simpa using profile_rpow_small_base hs hs' zero_lt_one hp
  have hsh : s ≤ s^(p/2) := by
    simpa using profile_rpow_small_base hs hs' (show 0 < p/2 by linarith)
      (show p/2 ≤ 1 by linarith)
  rw [abs_le]
  constructor <;> nlinarith [Real.rpow_nonneg hs p, mul_nonneg hs (sub_nonneg.mpr hs')]

theorem profile_power_defect_ordered {a b d p : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hd : a-b ≤ d) (hd' : d ≤ a+b) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    |d^p - a^p - b^p| ≤ 3 * Real.sqrt (a^p * b^p) := by
  rcases (hb.trans hba).eq_or_lt with he | ha
  · have hb' : b = 0 := by linarith
    have hd0 : d = 0 := by linarith
    simp [← he, hb', hd0, Real.zero_rpow (show p ≠ 0 by linarith)]
  let s := b/a
  let w := d/a
  have hs : 0 ≤ s := div_nonneg hb ha.le
  have hs' : s ≤ 1 := (div_le_one ha).mpr hba
  have hw : 1-s ≤ w := by dsimp [w,s]; rw [le_div_iff₀ ha]; field_simp [ha.ne']; nlinarith
  have hw' : w ≤ 1+s := by dsimp [w,s]; rw [div_le_iff₀ ha]; field_simp [ha.ne']; nlinarith
  have hw0 : 0 ≤ w := by linarith
  have hb' : b = a*s := by dsimp [s]; field_simp
  have hd0 : d = a*w := by dsimp [w]; field_simp
  have h := mul_le_mul_of_nonneg_left (profile_unit_defect hs hs' hw hw' hp hp')
    (Real.rpow_nonneg ha.le p)
  have hsqrt : Real.sqrt (s ^ p) = s^(p/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs]
    congr 1 <;> ring
  calc
    |d^p-a^p-b^p| = a^p * |w^p-1-s^p| := by
      conv_lhs => rw [hd0, hb', Real.mul_rpow ha.le hw0, Real.mul_rpow ha.le hs,
        show a^p*w^p-a^p-a^p*s^p = a^p*(w^p-1-s^p) by ring, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg ha.le p)]
    _ ≤ _ := h
    _ = 3 * Real.sqrt (a^p*b^p) := by
      conv_rhs => rw [hb', Real.mul_rpow ha.le hs, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg ha.le p), hsqrt]
      ring

theorem profile_power_defect {E : Type*} [NormedAddCommGroup E] (x y : E)
    {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) :
    |‖x+y‖^p - ‖x‖^p - ‖y‖^p| ≤ 3 * Real.sqrt (‖x‖^p * ‖y‖^p) := by
  have hl (a b : E) : ‖a‖ - ‖b‖ ≤ ‖a+b‖ := by
    have h := norm_add_le (a+b) (-b)
    simpa only [add_neg_cancel_right, norm_neg, sub_le_iff_le_add] using h
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact profile_power_defect_ordered (norm_nonneg y) h (hl x y) (norm_add_le x y) hp hp'
  · have hh := profile_power_defect_ordered (norm_nonneg x) h (hl y x) (norm_add_le y x) hp hp'
    rwa [add_comm y x, sub_sub, add_comm (‖y‖^p), ← sub_sub, mul_comm (‖y‖^p)] at hh

theorem profile_cost_error {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {u v : Ω → E} {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hu : Integrable (fun z => ‖u z‖ ^ p) μ) (hv : Integrable (fun z => ‖v z‖ ^ p) μ)
    (hm : AEStronglyMeasurable (fun z => ‖u z + v z‖ ^ p) μ) :
    |(∫ z, ‖u z + v z‖ ^ p ∂μ) - (∫ z, ‖u z‖ ^ p ∂μ) - (∫ z, ‖v z‖ ^ p ∂μ)| ≤
      3 * ∫ z, Real.sqrt (‖u z‖ ^ p * ‖v z‖ ^ p) ∂μ := by
  let g := fun z => ‖u z‖ ^ p
  let h := fun z => ‖v z‖ ^ p
  let s := fun z => ‖u z + v z‖ ^ p
  let a := fun z => Real.sqrt (g z * h z)
  have hgn (z) : 0 ≤ g z := Real.rpow_nonneg (norm_nonneg _) _
  have hhn (z) : 0 ≤ h z := Real.rpow_nonneg (norm_nonneg _) _
  have hsn (z) : 0 ≤ s z := Real.rpow_nonneg (norm_nonneg _) _
  have ha (z) : a z ≤ g z + h z := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (hgn z) (hhn z), ?_⟩
    nlinarith [sq_nonneg (g z), sq_nonneg (h z), mul_nonneg (hgn z) (hhn z)]
  have hi : Integrable a μ := by
    apply (hu.add hv).mono'
    · exact Real.continuous_sqrt.comp_aestronglyMeasurable (hu.1.mul hv.1)
    · refine .of_forall fun z => ?_
      change ‖a z‖ ≤ g z + h z
      rw [Real.norm_of_nonneg (show 0 ≤ a z from Real.sqrt_nonneg _)]
      exact ha z
  have he (z) : |s z - g z - h z| ≤ 3 * a z := profile_power_defect _ _ hp hp'
  have hs : Integrable s μ := by
    apply ((hu.add hv).const_mul (4 : ℝ)).mono' hm
    refine .of_forall fun z => ?_
    change ‖s z‖ ≤ 4 * (g z + h z)
    rw [Real.norm_of_nonneg (hsn z)]
    linarith [(abs_le.mp (he z)).2, ha z]
  change |(∫ z, s z ∂μ) - (∫ z, g z ∂μ) - (∫ z, h z ∂μ)| ≤ 3 * ∫ z, a z ∂μ
  calc
    _ = ‖∫ z, s z - g z - h z ∂μ‖ := by
      rw [integral_sub (hs.sub hu) hv, integral_sub hs hu, Real.norm_eq_abs]
    _ ≤ ∫ z, ‖s z - g z - h z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, 3 * a z ∂μ := by
      apply integral_mono ((hs.sub hu).sub hv).norm (hi.const_mul _)
      intro z
      change ‖s z - g z - h z‖ ≤ 3 * a z
      rw [Real.norm_eq_abs]
      exact he z
    _ = _ := integral_const_mul _ _

theorem profile_cost_limit {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {l : Filter ι} {u : Ω → E} {v : ι → Ω → E} {p H : ℝ}
    (hp : 1 ≤ p) (hp' : p ≤ 2) (hu : Integrable (fun z => ‖u z‖ ^ p) μ)
    (hv : ∀ᶠ i in l, Integrable (fun z => ‖v i z‖ ^ p) μ)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (fun z => ‖u z + v i z‖ ^ p) μ)
    (hc : ∀ᶠ i in l, (∫ z, ‖v i z‖ ^ p ∂μ) = H)
    (hcross : Tendsto (fun i => ∫ z, Real.sqrt (‖u z‖ ^ p * ‖v i z‖ ^ p) ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ z, ‖u z + v i z‖ ^ p ∂μ) l (𝓝 ((∫ z, ‖u z‖ ^ p ∂μ) + H)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := ((tendsto_const_nhds (x := (3 : ℝ))).mul hcross)
  have hlt := ht.eventually_lt_const (show 3 * (0 : ℝ) < ε by simpa using hε)
  filter_upwards [hlt, hv, hm, hc] with i hi hvi hmi hci
  rw [Real.dist_eq, ← sub_sub, ← hci]
  exact (profile_cost_error hp hp' hu hvi hmi).trans_lt hi

theorem profile_force_cost {u v : ProfileZ → ProfileX}
    (hu : Integrable fun z => ‖u z‖ ^ (5/3 : ℝ))
    (hv : Integrable fun z => ‖v z‖ ^ (5/3 : ℝ))
    (hmu : StronglyMeasurable u) (hmv : StronglyMeasurable v)
    (hz : ∀ z : ProfileZ, z.2 ≤ 0 → u z = 0) :
    Tendsto (fun r => ∫ z, ‖u z + profileField 3 r v z‖ ^ (5/3 : ℝ)) atTop
      (𝓝 ((∫ z, ‖u z‖ ^ (5/3 : ℝ)) + ∫ z, ‖v z‖ ^ (5/3 : ℝ))) := by
  let p : ℝ := 5/3
  have hk : 3*p = 5 := by norm_num [p]
  have hdens (a : ProfileZ → ProfileX) (ha : StronglyMeasurable a) :
      StronglyMeasurable (fun z => ‖a z‖ ^ p) :=
    (ha.norm.measurable.pow_const p).stronglyMeasurable
  have hmd := hdens v hmv
  have hmrv (r : ℝ) : StronglyMeasurable (profileField 3 r v) := by
    have hm : Measurable (profilePull r) := by unfold profilePull; fun_prop
    exact (hmv.comp_measurable hm).const_smul ((r ^ (3 : ℝ))⁻¹)
  apply profile_cost_limit (v := fun r => profileField 3 r v) (p := p)
    (by norm_num [p]) (by norm_num [p]) hu
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [show (fun z => ‖profileField 3 r v z‖ ^ p) = profileMass r (fun z => ‖v z‖ ^ p)
      from funext (profile_field_density hr hk v)]
    exact profile_mass_integrable hr hv hmd
  · exact .of_forall fun r => (hdens _ (hmu.add (hmrv r))).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    calc
      _ = ∫ z, profileMass r (fun y => ‖v y‖ ^ p) z :=
        integral_congr_ae (.of_forall (profile_field_density hr hk v))
      _ = _ := profile_integral_mass hr hmd
  · exact profile_field_affinity (by norm_num [p] : 0 < p) hk hu hv hmd hz

theorem profile_correction_ball {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (Φ : E → E) {δ : ℝ} (hδ : 0 ≤ δ) (hzero : ‖Φ 0‖ ≤ δ)
    (hlip : ∀ x y, ‖x‖ ≤ 2*δ → ‖y‖ ≤ 2*δ →
      ‖Φ x - Φ y‖ ≤ (1/2 : ℝ) * ‖x-y‖) :
    ∃ w, Φ w = w ∧ ‖w‖ ≤ 2*δ := by
  let S := Metric.closedBall (0 : E) (2*δ)
  have hS (x : E) : x ∈ S ↔ ‖x‖ ≤ 2*δ := by simp [S, Metric.mem_closedBall, dist_zero_right]
  have h0 : (0 : E) ∈ S := (hS _).2 (by simpa using (show 0 ≤ 2*δ by positivity))
  letI : Nonempty S := ⟨⟨0,h0⟩⟩
  letI : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  let Ψ : S → S := fun x => ⟨Φ x, (hS _).2 (by
    have h := hlip x 0 ((hS _).1 x.property) ((hS _).1 h0)
    rw [sub_zero] at h
    have ht := norm_add_le (Φ x - Φ 0) (Φ 0)
    rw [sub_add_cancel] at ht
    linarith [(hS _).1 x.property])⟩
  have hc : ContractingWith (1/2 : ℝ≥0) Ψ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (Φ x) (Φ y) ≤ ((1/2 : ℝ≥0) : ℝ) * dist (x : E) (y : E)
    simpa [dist_eq_norm] using hlip x y ((hS _).1 x.property) ((hS _).1 y.property)
  let w := ContractingWith.fixedPoint Ψ hc
  refine ⟨w.val, ?_, (hS _).1 w.property⟩
  exact congrArg Subtype.val hc.fixedPoint_isFixedPt

theorem profile_quadratic_correction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E →L[ℝ] E →L[ℝ] E) (e : E) (hsmall : 8 * ‖B‖ * ‖e‖ ≤ 1) :
    ∃ w, e + B w w = w ∧ ‖w‖ ≤ 2 * ‖e‖ := by
  apply profile_correction_ball (fun w => e + B w w) (norm_nonneg e) (by simp)
  intro x y hx hy
  have hb (a b : E) : ‖B a b‖ ≤ ‖B‖ * ‖a‖ * ‖b‖ :=
    ((B a).le_opNorm b).trans (mul_le_mul_of_nonneg_right (B.le_opNorm a) (norm_nonneg b))
  have hid : (e + B x x) - (e + B y y) = B x (x-y) + B (x-y) y := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  calc
    _ = ‖B x (x-y) + B (x-y) y‖ := congrArg norm hid
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add (hb x (x-y)) (hb (x-y) y)
    _ = (‖B‖ * (‖x‖ + ‖y‖)) * ‖x-y‖ := by ring
    _ ≤ (1/2 : ℝ) * ‖x-y‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have h := mul_le_mul_of_nonneg_left (add_le_add hx hy) (norm_nonneg B)
      linarith
```
