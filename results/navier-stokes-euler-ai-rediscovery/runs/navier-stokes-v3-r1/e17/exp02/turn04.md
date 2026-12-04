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
        A 3^3 / A 2^2 := by field_simp [hp.ne'] <;> ring
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mp
    rw [← halg]
    linarith only [young (A 3 / A 2) (div_nonneg (hn 3) hp.le)]

private theorem restart_ninth_power_slice
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {e : ℝ → α → E} {a b M ε : ℝ} (hab : a < b) (hε : 0 ≤ ε)
    {Good : ℝ → Prop}
    (hi : IntegrableOn (fun t => restartMoment μ 5 (e t)) (Ioo a b))
    (hQ : (∫ t in Ioo a b, restartMoment μ 5 (e t)) ≤ ε^5)
    (hg : ∀ᵐ t ∂volume.restrict (Ioo a b), Good t ∧
      Integrable (fun x => ‖e t x‖^2) μ ∧ Integrable (fun x => ‖e t x‖^3) μ ∧
      Integrable (fun x => ‖e t x‖^5) μ ∧ restartMoment μ 2 (e t) ≤ M^2) :
    ∃ t ∈ Ioo a b, Good t ∧
      restartMoment μ 3 (e t) ^ 3 * (b-a) ≤ M^4 * ε^5 := by
  obtain ⟨t, ht, ⟨hgood, i2, i3, i5, h2⟩, h5⟩ := restart_average_slice hab hi hQ hg
  have hp := sub_pos.mpr hab
  have h2n : 0 ≤ restartMoment μ 2 (e t) := integral_nonneg fun x => sq_nonneg _
  have h2sq : restartMoment μ 2 (e t) ^ 2 ≤ M^4 := calc
    _ ≤ (M^2)^2 := pow_le_pow_left₀ h2n h2 2
    _ = _ := by ring
  refine ⟨t, ht, hgood, ?_⟩
  calc
    _ ≤ (restartMoment μ 5 (e t) * restartMoment μ 2 (e t)^2) * (b-a) :=
      mul_le_mul_of_nonneg_right (restart_moment_interpolation i2 i3 i5) hp.le
    _ ≤ (ε^5 / (b-a) * M^4) * (b-a) := mul_le_mul_of_nonneg_right
      (mul_le_mul h5 h2sq (sq_nonneg _) (div_nonneg (pow_nonneg hε _) hp.le)) hp.le
    _ = _ := by field_simp [hp.ne']

#check memLp_iff_integrable_norm_rpow
#check eLpNorm_mono_ae
#check lpNorm_eq_integral_norm_rpow_toReal
#check integral_norm_rpow_eq_rpow_lpNorm
#check integral_Ioi_of_hasDerivAt_of_tendsto
#check integral_Ioi_of_hasDerivAt_of_tendsto'
#check integral_Ioi_rpow_of_lt
#check integrableOn_Ioi_rpow_of_lt
#check integral_comp_add_Ioi
#check integrableOn_Ioi_comp_add_iff
```
