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

private theorem restart_moment_interpolation
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {h : α → E}
    (i2 : Integrable (fun x => ‖h x‖ ^ 2) μ)
    (i3 : Integrable (fun x => ‖h x‖ ^ 3) μ)
    (i5 : Integrable (fun x => ‖h x‖ ^ 5) μ) :
    (∫ x, ‖h x‖ ^ 3 ∂μ) ^ 3 ≤
      (∫ x, ‖h x‖ ^ 5 ∂μ) * (∫ x, ‖h x‖ ^ 2 ∂μ) ^ 2 := by
  let A (j : ℕ) := ∫ x, ‖h x‖ ^ j ∂μ
  change A 3 ^ 3 ≤ A 5 * A 2 ^ 2
  have hn (j : ℕ) : 0 ≤ A j := integral_nonneg fun x => pow_nonneg (norm_nonneg _) _
  have young (k : ℝ) (hk : 0 ≤ k) : 3*k^2*A 3 ≤ A 5 + 2*k^3*A 2 := by
    calc
      _ = ∫ x, (3*k^2) * ‖h x‖^3 ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ x, ‖h x‖^5 + (2*k^3) * ‖h x‖^2 ∂μ := by
        apply integral_mono (i3.const_mul _) (i5.add (i2.const_mul _))
        intro x
        nlinarith only [mul_nonneg
          (mul_nonneg (sq_nonneg (‖h x‖ - k)) (show 0 ≤ ‖h x‖ + 2*k by positivity))
          (sq_nonneg ‖h x‖)]
      _ = _ := by rw [integral_add i5 (i2.const_mul _), integral_const_mul]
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
```
