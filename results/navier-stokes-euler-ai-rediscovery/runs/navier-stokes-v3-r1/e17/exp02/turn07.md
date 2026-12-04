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
  have hmass : volume (Ioo a b) ≠ 0 := by simp [Real.volume_Ioo, hab]
  have hconst : (∫ _ in Ioo a b, c) = Q := by
    rw [setIntegral_const]
    simp [measureReal_def, Real.volume_Ioo, (sub_pos.mpr hab).le, c, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hab.ne']
  by_contra hn
  have hlt : ∀ᵐ t ∂volume.restrict (Ioo a b), c < F t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hg] with t ht htgood
    exact lt_of_not_ge (fun h => hn ⟨t, ht, htgood, h⟩)
  have hd : IntegrableOn (fun t => F t - c) (Ioo a b) := hi.sub hc
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] (fun t => F t - c) :=
    hlt.mono fun _ h => sub_nonneg.mpr h.le
  have hz : (∫ t in Ioo a b, F t - c) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hnn)
    rw [integral_sub hi hc, hconst]
    linarith
  have he := (integral_eq_zero_iff_of_nonneg_ae hnn hd).mp hz
  have hemp : (univ : Set ℝ) =ᵐ[volume.restrict (Ioo a b)] ∅ := by
    filter_upwards [hlt, he] with t ht heq
    change F t - c = 0 at heq
    exact (ne_of_gt (sub_pos.mpr ht) heq).elim
  exact hmass (by simpa using measure_congr hemp)

private noncomputable def restartMoment
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (j : ℕ) (h : α → E) : ℝ := ∫ x, ‖h x‖ ^ j ∂μ

private theorem restart_moment_interpolation
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {h : α → E}
    (i2 : Integrable (fun x => ‖h x‖ ^ 2) μ)
    (i3 : Integrable (fun x => ‖h x‖ ^ 3) μ)
    (i5 : Integrable (fun x => ‖h x‖ ^ 5) μ) :
    restartMoment μ 3 h ^ 3 ≤ restartMoment μ 5 h * restartMoment μ 2 h ^ 2 := by
  let A (j : ℕ) := restartMoment μ j h
  change A 3 ^ 3 ≤ A 5 * A 2 ^ 2
  have hn (j : ℕ) : 0 ≤ A j := integral_nonneg fun x => pow_nonneg (norm_nonneg _) _
  have young (k : ℝ) (hk : 0 ≤ k) : 3*k^2*A 3 ≤ A 5 + 2*k^3*A 2 := by
    calc
      _ = ∫ x, (3*k^2) * ‖h x‖^3 ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ x, ‖h x‖^5 + (2*k^3) * ‖h x‖^2 ∂μ := by
        apply integral_mono (i3.const_mul _) (i5.add (i2.const_mul _))
        intro x
        change 3*k^2*‖h x‖^3 ≤ ‖h x‖^5 + 2*k^3*‖h x‖^2
        nlinarith only [mul_nonneg
          (mul_nonneg (sq_nonneg (‖h x‖ - k)) (show 0 ≤ ‖h x‖ + 2*k by positivity))
          (sq_nonneg ‖h x‖)]
      _ = _ := by
        rw [integral_add i5 (i2.const_mul _), integral_const_mul]
        rfl
  rcases (hn 2).eq_or_lt with hz | hp
  · have he := (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x => sq_nonneg ‖h x‖) i2).mp hz.symm
    have hz3 : A 3 = 0 := by
      calc
        _ = ∫ _ : α, (0 : ℝ) ∂μ := by
          apply integral_congr_ae
          filter_upwards [he] with x hx
          change ‖h x‖ ^ 2 = 0 at hx
          have hx' : ‖h x‖ = 0 := by simpa using hx
          simp [hx']
        _ = 0 := by simp
    simp [hz3, ← hz]
  · have halg : 3*(A 3 / A 2)^2*A 3 - 2*(A 3 / A 2)^3*A 2 =
        A 3^3 / A 2^2 := by field_simp [hp.ne']; ring
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mp
    rw [← halg]
    linarith only [young (A 3 / A 2) (div_nonneg (hn 3) hp.le)]

private theorem restart_lpNorm_power
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {h : α → E} (j : ℕ) (hj : j ≠ 0) (hm : AEStronglyMeasurable h μ) :
    lpNorm h (j : ENNReal) μ ^ j = restartMoment μ j h := by
  have hp : (j : ENNReal) ≠ 0 := by exact_mod_cast hj
  rw [lpNorm_eq_integral_norm_rpow_toReal hp (by simp) hm]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun x => pow_nonneg (norm_nonneg _) j) hj

private theorem restart_trial_slice
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {e w : ℝ → α → E} {a b M ε S r : ℝ} {Good : ℝ → Prop}
    (hab : a < b) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hi : IntegrableOn (fun t => restartMoment μ 5 (e t)) (Ioo a b))
    (hQ : (∫ t in Ioo a b, restartMoment μ 5 (e t)) ≤ ε^5)
    (hg : ∀ᵐ t ∂volume.restrict (Ioo a b), Good t ∧
      MemLp (w t) 3 μ ∧ lpNorm (w t) 3 μ ≤ S ∧
      MemLp (e t) 2 μ ∧ MemLp (e t) 5 μ ∧ lpNorm (e t) 2 μ ≤ M)
    (hbudget : M^4 * ε^5 ≤ r^9 * (b-a)) :
    ∃ t ∈ Ioo a b, Good t ∧ lpNorm (w t + e t) 3 μ ≤ S+r := by
  obtain ⟨t, ht, ⟨hgood, hw, hS, he2, he5, hM⟩, h5⟩ :=
    restart_average_slice hab hi hQ hg
  have i2 : Integrable (fun x => ‖e t x‖^2) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      he2.integrable_norm_rpow (by norm_num) (by norm_num)
  have i5 : Integrable (fun x => ‖e t x‖^5) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      he5.integrable_norm_rpow (by norm_num) (by norm_num)
  have i3 : Integrable (fun x => ‖e t x‖^3) μ := by
    apply (i2.add i5).mono'
    · exact (continuous_pow 3).comp_aestronglyMeasurable he2.aestronglyMeasurable.norm
    · filter_upwards with x
      change ‖‖e t x‖ ^ 3‖ ≤ ‖e t x‖^2 + ‖e t x‖^5
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
      let z := ‖e t x‖
      change z^3 ≤ z^2 + z^5
      have hz : 0 ≤ z := norm_nonneg _
      by_cases h : z ≤ 1
      · nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h), pow_nonneg hz 5]
      · have h' : 0 ≤ z-1 := sub_nonneg.mpr (not_le.mp h).le
        nlinarith only [mul_nonneg (pow_nonneg hz 3)
          (mul_nonneg h' (show 0 ≤ z+1 by linarith)), sq_nonneg z]
  have h2n : 0 ≤ lpNorm (e t) 2 μ := by
    rw [← toReal_eLpNorm]; exact ENNReal.toReal_nonneg
  have h2sq : restartMoment μ 2 (e t) ^ 2 ≤ M^4 := calc
    _ = (lpNorm (e t) 2 μ ^ 2)^2 := by
      rw [← restart_lpNorm_power 2 (by decide) he2.aestronglyMeasurable]; rfl
    _ ≤ (M^2)^2 :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ h2n hM 2) 2
    _ = _ := by ring
  have hp := sub_pos.mpr hab
  have h9 : lpNorm (e t) 3 μ ^ 9 * (b-a) ≤ M^4 * ε^5 := calc
    _ = restartMoment μ 3 (e t)^3 * (b-a) := by
      rw [← restart_lpNorm_power 3 (by decide) he2.aestronglyMeasurable]
      norm_num only [Nat.cast_ofNat]; ring
    _ ≤ (restartMoment μ 5 (e t) * restartMoment μ 2 (e t)^2) * (b-a) :=
      mul_le_mul_of_nonneg_right (restart_moment_interpolation i2 i3 i5) hp.le
    _ ≤ (ε^5 / (b-a) * M^4) * (b-a) := mul_le_mul_of_nonneg_right
      (mul_le_mul h5 h2sq (sq_nonneg _) (div_nonneg (pow_nonneg hε _) hp.le)) hp.le
    _ = _ := by field_simp [hp.ne']
  have he : lpNorm (e t) 3 μ ≤ r := by
    by_contra! hh
    have hh' : r^9 < lpNorm (e t) 3 μ ^ 9 := by gcongr
    exact (not_lt_of_ge (h9.trans hbudget)) (mul_lt_mul_of_pos_right hh' hp)
  refine ⟨t, ht, hgood, ?_⟩
  exact (lpNorm_add_le hw (by norm_num : (1 : ENNReal) ≤ 3)).trans (add_le_add hS he)

private abbrev RestartSpace := EuclideanSpace ℝ (Fin 3)

private noncomputable def restartWeight (x : RestartSpace) : ℝ :=
  (1 + ‖x‖) ^ (-(9 : ℝ))

private theorem restartWeight_int : Integrable restartWeight :=
  integrable_one_add_norm (by norm_num [RestartSpace])

private theorem restartWeight_nn (x : RestartSpace) : 0 ≤ restartWeight x :=
  Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖x‖) _

set_option maxHeartbeats 1600000 in
private theorem restart_force_L3 {f : RestartSpace → ℝ → RestartSpace}
    (hf : AdmissibleForce f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0,
      Integrable (fun x => ‖f x t‖^3) ∧
      lpNorm (fun x => f x t) 3 volume ≤ B / (1+t)^3 := by
  obtain ⟨C, hC, hpt⟩ := Problem.force_slice_pointwise hf
  let W := (∫ x, restartWeight x) ^ ((3:ℝ)⁻¹)
  have hw0 : 0 ≤ ∫ x, restartWeight x := integral_nonneg restartWeight_nn
  refine ⟨C*W, mul_nonneg hC (Real.rpow_nonneg hw0 _), ?_⟩
  intro t ht
  let d := C / (1+t)^3
  have hd : 0 ≤ d := div_nonneg hC (by positivity)
  have hm (x : RestartSpace) : ‖f x t‖^3 ≤ d^3 * restartWeight x := calc
    _ ≤ (d / (1+‖x‖)^3)^3 := pow_le_pow_left₀ (norm_nonneg _) (hpt x t ht) 3
    _ = _ := by
      unfold restartWeight
      rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, div_pow, ← pow_mul]
      norm_num [div_eq_mul_inv]
  have hfc := Problem.force_slice_continuous hf ht
  have hg := restartWeight_int.const_mul (d^3)
  have hi : Integrable (fun x => ‖f x t‖^3) := by
    apply hg.mono' (hfc.norm.pow 3).aestronglyMeasurable
    filter_upwards with x
    change ‖‖f x t‖ ^ 3‖ ≤ d^3 * restartWeight x
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
    exact hm x
  refine ⟨hi, ?_⟩
  have hI : (∫ x, ‖f x t‖^3) ≤ d^3 * ∫ x, restartWeight x := calc
    _ ≤ ∫ x, d^3 * restartWeight x := integral_mono hi hg hm
    _ = _ := integral_const_mul _ _
  have hroot : (d^3) ^ ((3:ℝ)⁻¹) = d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd]
    norm_num
  have h3 : (3 : ENNReal).toReal = (3:ℝ) := by norm_num
  calc
    _ = (∫ x, ‖f x t‖^3) ^ ((3:ℝ)⁻¹) := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
        hfc.aestronglyMeasurable, h3]
      simp only [Real.rpow_ofNat]
    _ ≤ (d^3 * ∫ x, restartWeight x) ^ ((3:ℝ)⁻¹) :=
      Real.rpow_le_rpow (integral_nonneg fun x => pow_nonneg (norm_nonneg _) 3) hI (by positivity)
    _ = d * W := by rw [Real.mul_rpow (pow_nonneg hd _) hw0, hroot]
    _ = _ := by dsimp only [d]; ring

private theorem restart_time_weight {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => 1 / (1+t)^3) (Ioi a) ∧
    (∫ t in Ioi a, 1 / (1+t)^3) = 1 / (2 * (1+a)^2) := by
  let G := (Ioi (1+a)).indicator (fun y : ℝ => y ^ (-(3:ℝ)))
  have hp : 0 < 1+a := by linarith
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hp)
  have hshift : (Ioi a).indicator (fun t : ℝ => 1 / (1+t)^3) =
      G ∘ (fun t : ℝ => 1+t) := by
    funext t
    by_cases ht : a < t
    · have h₁ : t ∈ Ioi a := ht
      have h₂ : 1+t ∈ Ioi (1+a) := by change 1+a < 1+t; linarith
      simp only [G, Function.comp_apply, indicator_of_mem h₁, indicator_of_mem h₂]
      rw [Real.rpow_neg (by linarith : 0 ≤ 1+t), Real.rpow_ofNat, one_div]
    · have h₁ : t ∉ Ioi a := ht
      have h₂ : 1+t ∉ Ioi (1+a) := fun h => ht (lt_of_add_lt_add_left h)
      simp only [G, Function.comp_apply, indicator_of_notMem h₁, indicator_of_notMem h₂]
  constructor
  · apply (integrable_indicator_iff measurableSet_Ioi).mp
    rw [hshift]
    exact ((measurePreserving_add_left volume (1:ℝ)).integrable_comp_emb
      (MeasurableEquiv.addLeft (1:ℝ)).measurableEmbedding).mpr hG
  · rw [← integral_indicator measurableSet_Ioi, hshift]
    calc
      _ = ∫ y, G y := integral_add_left_eq_self G 1
      _ = ∫ y in Ioi (1+a), y ^ (-(3:ℝ)) := integral_indicator measurableSet_Ioi
      _ = _ := by
        rw [integral_Ioi_rpow_of_lt (by norm_num) hp,
          show -(3:ℝ)+1 = -(2:ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_ofNat]
        field_simp [hp.ne'] <;> ring

private theorem restart_projected_tail {f : RestartSpace → ℝ → RestartSpace}
    (hf : AdmissibleForce f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (D a : ℝ) (g : ℝ → ℝ), 0 ≤ D → 0 ≤ a →
      AEStronglyMeasurable g (volume.restrict (Ioi a)) →
      (∀ t > a, 0 ≤ g t ∧ g t ≤ D * lpNorm (fun x => f x t) 3 volume) →
      IntegrableOn g (Ioi a) ∧ (∫ t in Ioi a, g t) ≤ D*B / (2 * (1+a)^2) := by
  obtain ⟨B,hB,hf3⟩ := restart_force_L3 hf
  refine ⟨B,hB,?_⟩
  intro D a g hD ha hg hb
  obtain ⟨hi,he⟩ := restart_time_weight ha
  have hmaj : ∀ᵐ t ∂volume.restrict (Ioi a), ‖g t‖ ≤ (D*B) * (1/(1+t)^3) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hh := hb t ht
    rw [Real.norm_eq_abs, abs_of_nonneg hh.1]
    calc
      _ ≤ D * (B / (1+t)^3) := hh.2.trans
        (mul_le_mul_of_nonneg_left (hf3 t (ha.trans (le_of_lt ht))).2 hD)
      _ = _ := by ring
  have hi' := hi.const_mul (D*B)
  have hgi : IntegrableOn g (Ioi a) := hi'.mono' hg hmaj
  refine ⟨hgi, ?_⟩
  calc
    _ ≤ ∫ t in Ioi a, (D*B) * (1/(1+t)^3) := integral_mono_ae hgi hi'
      (hmaj.mono fun t h => (le_abs_self (g t)).trans h)
    _ = _ := by rw [integral_const_mul, he]; ring
```
