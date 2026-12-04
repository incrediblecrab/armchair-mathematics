```lean
private theorem force_square_envelope
    (f : V → ℝ → V) (hf : AdmissibleForce f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, 0 ≤ t →
      Integrable (fun x => ‖f x t‖ ^ 2) ∧
      (∫ x, ‖f x t‖ ^ 2) ≤ L / (1 + t) ^ 4 := by
  obtain ⟨C, hC⟩ := hf.decay 0 4
  let W := fun x : V => 1 / (1 + ‖x‖) ^ 4
  have hW : Integrable W := by
    have H := integrable_one_add_norm (E := V) (μ := volume) (r := 4) (by norm_num [V])
    refine H.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp [W]
    rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖x‖)]
    norm_num [one_div]
  refine ⟨C ^ 2 * ∫ x, W x, mul_nonneg (sq_nonneg _)
    (integral_nonneg fun x => by dsimp [W]; positivity), ?_⟩
  intro t ht
  have hbound (x : V) :
      ‖f x t‖ ^ 2 ≤ (C ^ 2 / (1 + t) ^ 4) * W x := by
    have hd := hC x t ht
    rw [norm_iteratedFDerivWithin_zero] at hd
    change ‖f x t‖ ≤ C / (1 + ‖x‖ + t) ^ (4 : ℝ) at hd
    have hpow (a : ℝ) : a ^ (4 : ℝ) = a ^ (4 : ℕ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_natCast a 4
    rw [hpow] at hd
    have hx : 0 < 1 + ‖x‖ := by positivity
    have ht' : 0 < 1 + t := by positivity
    have hxt : 0 < 1 + ‖x‖ + t := by positivity
    have h₁ := pow_le_pow_left₀ hx.le (by linarith : 1 + ‖x‖ ≤ 1 + ‖x‖ + t) 2
    have h₂ := pow_le_pow_left₀ ht'.le
      (by linarith [norm_nonneg x] : 1 + t ≤ 1 + ‖x‖ + t) 2
    have hsm : (1 + ‖x‖) ^ 2 * (1 + t) ^ 2 ≤ (1 + ‖x‖ + t) ^ 4 := by
      calc
        _ ≤ (1 + ‖x‖ + t) ^ 2 * (1 + ‖x‖ + t) ^ 2 :=
          mul_le_mul h₁ h₂ (sq_nonneg _) (sq_nonneg _)
        _ = _ := by ring
    have hc' : ‖f x t‖ * ((1 + ‖x‖) ^ 2 * (1 + t) ^ 2) ≤ C :=
      (mul_le_mul_of_nonneg_left hsm (norm_nonneg _)).trans
        ((le_div_iff₀ (pow_pos hxt 4)).mp hd)
    have hsq := pow_le_pow_left₀ (by positivity) hc' 2
    dsimp [W]
    field_simp [hx.ne', ht'.ne']
    nlinarith only [hsq]
  have hmaj := hW.const_mul (C ^ 2 / (1 + t) ^ 4)
  have hc : Continuous (fun x : V => f x t) :=
    hf.smooth.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun x => ⟨mem_univ _, ht⟩)
  have hi : Integrable (fun x => ‖f x t‖ ^ 2) := by
    apply hmaj.mono' (hc.norm.pow 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hbound x
  refine ⟨hi, (integral_mono hi hmaj hbound).trans_eq ?_⟩
  rw [integral_const_mul]
  ring

private theorem reflected_force_meas (f : V → ℝ → V) (hf : AdmissibleForce f) :
    StronglyMeasurable (fun t : ℝ => ∫ x, ‖f x |t|‖ ^ 2) := by
  have hg : Continuous (fun z : V × ℝ => (z.1, |z.2|)) :=
    continuous_fst.prodMk continuous_snd.abs
  have hs : ∀ z : V × ℝ, (z.1, |z.2|) ∈ (univ : Set V) ×ˢ Ici (0 : ℝ) :=
    fun z => ⟨mem_univ _, abs_nonneg z.2⟩
  have hc : Continuous (fun z : V × ℝ => f z.1 |z.2|) :=
    hf.smooth.continuousOn.comp_continuous hg hs
  exact (hc.norm.pow 2).stronglyMeasurable.integral_prod_left

private theorem force_tail_of_envelope (f : V → ℝ → V) (hf : AdmissibleForce f)
    {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T)
    (henv : ∀ t : ℝ, 0 ≤ t → (∫ x, ‖f x t‖ ^ 2) ≤ L / (1 + t) ^ 4) :
    IntegrableOn (fun t => ∫ x, ‖f x t‖ ^ 2) (Ioi T) ∧
    (∫ t in Ioi T, ∫ x, ‖f x t‖ ^ 2) ≤ L / (3 * T ^ 3) := by
  let q := fun t : ℝ => ∫ x, ‖f x t‖ ^ 2
  have hn (t : ℝ) : 0 ≤ q t := integral_nonneg fun x => sq_nonneg _
  have hmem := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))
  have heq : (fun t : ℝ => ∫ x, ‖f x |t|‖ ^ 2) =ᵐ[volume.restrict (Ioi T)] q := by
    filter_upwards [hmem] with t ht
    dsimp [q]
    rw [abs_of_nonneg (hT.trans ht).le]
  have hmeas : AEStronglyMeasurable q (volume.restrict (Ioi T)) :=
    (reflected_force_meas f hf).aestronglyMeasurable.congr heq
  have hi : IntegrableOn (fun t : ℝ => t ^ (-4 : ℝ)) (Ioi T) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hT
  have hmaj : IntegrableOn (fun t : ℝ => L * t ^ (-4 : ℝ)) (Ioi T) :=
    Integrable.const_mul hi L
  have hle : q ≤ᵐ[volume.restrict (Ioi T)] (fun t : ℝ => L * t ^ (-4 : ℝ)) := by
    filter_upwards [hmem] with t ht
    have ht' : 0 < t := hT.trans ht
    have hp : t ^ (4 : ℕ) ≤ (1 + t) ^ (4 : ℕ) :=
      pow_le_pow_left₀ ht'.le (by linarith) 4
    have hr : t ^ (-4 : ℝ) = (t ^ (4 : ℕ))⁻¹ := by
      rw [Real.rpow_neg ht'.le]
      norm_num
    calc
      q t ≤ L / (1 + t) ^ 4 := henv t ht'.le
      _ ≤ L / t ^ 4 := div_le_div_of_nonneg_left hL (pow_pos ht' 4) hp
      _ = _ := by rw [hr, div_eq_mul_inv]
  have hiq : IntegrableOn q (Ioi T) := hmaj.mono' hmeas (by
    filter_upwards [hle] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn t)] using ht)
  refine ⟨hiq, (integral_mono_ae hiq hmaj hle).trans_eq ?_⟩
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hT,
    show (-4 : ℝ) + 1 = -3 by norm_num, Real.rpow_neg hT.le]
  norm_num <;> field_simp [hT.ne']

private theorem inverse_square_budget {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, B / (1 + r) ^ 2) ≤ B := by
  have hd (r : ℝ) (hr : 0 ≤ r) :
      HasDerivAt (fun z : ℝ => -(B / (1 + z))) (B / (1 + r) ^ 2) r := by
    have hden := (hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_id r)
    have h := ((hasDerivAt_const r B).div hden (by change 1 + r ≠ 0; linarith)).neg
    change HasDerivAt (fun z : ℝ => -(B / (1 + z)))
      (-((0 * (1 + r) - B * (0 + 1)) / (1 + r) ^ 2)) r at h
    simpa [neg_div] using h
  have hc : ContinuousOn (fun r : ℝ => B / (1 + r) ^ 2) (Icc 0 t) := by
    apply continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
    intro r hr
    exact pow_ne_zero _ (by change 1 + r ≠ 0; linarith [hr.1])
  have hi : IntervalIntegrable (fun r : ℝ => B / (1 + r) ^ 2) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ht]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hd r (by rw [uIcc_of_le ht] at hr; exact hr.1)) hi]
  have hnon : 0 ≤ B / (1 + t) := by positivity
  simp only [add_zero, div_one]
  linarith

private theorem sqrt_force_budget {q : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hq : ∀ t ≥ 0, q t ≤ L / (1 + t) ^ 4)
    (hmeas : StronglyMeasurable (fun t : ℝ => q |t|)) :
    ∀ t ≥ 0, IntervalIntegrable (fun r => Real.sqrt (q r)) volume 0 t ∧
      (∫ r in (0 : ℝ)..t, Real.sqrt (q r)) ≤ Real.sqrt L := by
  intro t ht
  let g := fun r : ℝ => Real.sqrt L / (1 + r) ^ 2
  have hg (r : ℝ) (hr : 0 ≤ r) : Real.sqrt (q r) ≤ g r := by
    have h := Real.sqrt_le_sqrt (hq r hr)
    rw [Real.sqrt_div hL] at h
    have he : Real.sqrt ((1 + r) ^ 4) = (1 + r) ^ 2 := by
      rw [show (1 + r) ^ 4 = ((1 + r) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)]
    rwa [he] at h
  have hgc : ContinuousOn g (Icc 0 t) := by
    apply continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
    intro r hr
    exact pow_ne_zero _ (by change 1 + r ≠ 0; linarith [hr.1])
  have hgi : IntervalIntegrable g volume 0 t :=
    (show ContinuousOn g (uIcc 0 t) by rwa [uIcc_of_le ht]).intervalIntegrable
  have hm := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := t))
  have hs : AEStronglyMeasurable (fun r => Real.sqrt (q r)) (volume.restrict (Ioc 0 t)) := by
    apply (Real.continuous_sqrt.comp_stronglyMeasurable hmeas).aestronglyMeasurable.congr
    filter_upwards [hm] with r hr
    simp [abs_of_nonneg hr.1.le]
  have hi : IntervalIntegrable (fun r => Real.sqrt (q r)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hgi ⊢
    apply hgi.mono' hs
    filter_upwards [hm] with r hr
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hg r hr.1.le
  exact ⟨hi, (intervalIntegral.integral_mono_on ht hi hgi
    (fun r hr => hg r hr.1)).trans (inverse_square_budget (Real.sqrt_nonneg L) ht)⟩

private theorem admissible_force_budgets (f : V → ℝ → V) (hf : AdmissibleForce f) :
    let q := fun t : ℝ => ∫ x, ‖f x t‖ ^ 2
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ t ≥ 0, Integrable (fun x => ‖f x t‖ ^ 2) ∧
        IntervalIntegrable (fun r => Real.sqrt (q r)) volume 0 t ∧
        (∫ r in (0 : ℝ)..t, Real.sqrt (q r)) ≤ B) ∧
      (∀ T > 0, IntegrableOn q (Ioi T) ∧
        (∫ r in Ioi T, q r) ≤ B ^ 2 / (3 * T ^ 3)) := by
  obtain ⟨L, hL, henv⟩ := force_square_envelope f hf
  let q := fun t : ℝ => ∫ x, ‖f x t‖ ^ 2
  have hq (t : ℝ) (ht : 0 ≤ t) : q t ≤ L / (1 + t) ^ 4 := (henv t ht).2
  have hs := sqrt_force_budget hL hq (reflected_force_meas f hf)
  refine ⟨Real.sqrt L, Real.sqrt_nonneg _, fun t ht => ⟨(henv t ht).1, hs t ht⟩, ?_⟩
  intro T hT
  simpa only [Real.sq_sqrt hL] using force_tail_of_envelope f hf hL hT hq

private theorem scalar_energy_dissipation
    {a b y : ℝ → ℝ} {ν A B U : ℝ}
    (hν : 0 < ν) (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (ha : ContinuousOn a (Icc 0 U))
    (ha₀ : ∀ r ∈ Icc 0 U, 0 ≤ a r)
    (hb₀ : ∀ r ∈ Icc 0 U, 0 ≤ b r)
    (hy₀ : ∀ r ∈ Icc 0 U, 0 ≤ y r)
    (hbi : ∀ t ∈ Icc 0 U, IntervalIntegrable b volume 0 t)
    (habi : ∀ t ∈ Icc 0 U, IntervalIntegrable (fun r => a r * b r) volume 0 t)
    (hbudget : ∀ t ∈ Icc 0 U, (∫ r in (0 : ℝ)..t, b r) ≤ B)
    (hE : ∀ t ∈ Icc 0 U,
      a t ^ 2 + 2 * ν * (∫ r in (0 : ℝ)..t, y r) ≤
        A ^ 2 + 2 * (∫ r in (0 : ℝ)..t, a r * b r)) :
    ∀ t ∈ Icc 0 U, a t ≤ A + 2 * B ∧
      (∫ r in (0 : ℝ)..t, y r) ≤ (A ^ 2 + 2 * (A + 2 * B) * B) / (2 * ν) := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 U).Nonempty from ⟨0, le_rfl, hU⟩) ha
  have sub {t r : ℝ} (ht : t ∈ Icc 0 U) (hr : r ∈ Icc 0 t) : r ∈ Icc 0 U :=
    ⟨hr.1, hr.2.trans ht.2⟩
  have work (t : ℝ) (ht : t ∈ Icc 0 U) :
      (∫ r in (0 : ℝ)..t, a r * b r) ≤ a s * B := by
    calc
      _ ≤ ∫ r in (0 : ℝ)..t, a s * b r :=
        intervalIntegral.integral_mono_on ht.1 (habi t ht) ((hbi t ht).const_mul _)
          (fun r hr => mul_le_mul_of_nonneg_right (hmax (sub ht hr)) (hb₀ r (sub ht hr)))
      _ = a s * (∫ r in (0 : ℝ)..t, b r) := by rw [intervalIntegral.integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbudget t ht) (ha₀ s hs)
  have hyint : 0 ≤ ∫ r in (0 : ℝ)..s, y r :=
    intervalIntegral.integral_nonneg hs.1 (fun r hr => hy₀ r (sub hs hr))
  have hsbound : a s ≤ A + 2 * B := by
    by_contra! h
    have hpos : 0 < a s := by linarith
    have hAs : A ≤ a s := by linarith
    nlinarith only [hE s hs, work s hs,
      mul_nonneg (show 0 ≤ 2 * ν by positivity) hyint,
      mul_pos (sub_pos.mpr h) hpos, mul_nonneg hA (sub_nonneg.mpr hAs)]
  intro t ht
  refine ⟨(hmax ht).trans hsbound, (le_div_iff₀ (by positivity : 0 < 2 * ν)).mpr ?_⟩
  have hw := (work t ht).trans (mul_le_mul_of_nonneg_right hsbound hB)
  nlinarith only [hE t ht, hw, sq_nonneg (a t)]
```
