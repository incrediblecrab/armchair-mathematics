```lean
open scoped Pointwise Topology
open Filter

theorem upper_slope' (n : ℕ) (V a p : ℝ)
    (h : ∀ t : ℝ, 0 < t → V + t*p ≤ (1+t*a)^n * V) :
    p ≤ (n : ℝ)*V*a := by
  have hd : HasDerivAt (fun t : ℝ => (1+t*a)^n * V) ((n : ℝ)*V*a) 0 := by
    convert (((((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1).pow n).mul_const V) using 1 <;>
      first | rfl | (ext t; rfl) | (try simp [id]; ring)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  simp only [zero_add, zero_mul, add_zero, one_pow, one_mul, smul_eq_mul]
  rw [← div_eq_inv_mul, le_div_iff₀ ht]
  linarith only [h t ht]

theorem lower_slope' (n : ℕ) (V a b p : ℝ)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, V - V*(1-t*a)^n*(1-t*b)^n ≤ t*p) :
    (n : ℝ)*V*(a+b) ≤ p := by
  have ha := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const a)).pow n
  have hb := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
    ((hasDerivAt_id (0 : ℝ)).mul_const b)).pow n
  have hd : HasDerivAt (fun t : ℝ => V - V*(1-t*a)^n*(1-t*b)^n)
      ((n : ℝ)*V*(a+b)) 0 := by
    convert (hasDerivAt_const (0 : ℝ) V).sub ((ha.const_mul V).mul hb) using 1 <;>
      first | rfl | (ext t; rfl) | (try simp [id]; ring)
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, h] with t ht he
  change 0 < t at ht
  simp only [zero_add, zero_mul, sub_zero, one_pow, mul_one, sub_self, smul_eq_mul]
  rw [← div_eq_inv_mul, div_le_iff₀ ht]
  linarith only [he]

noncomputable def pairFrame' (m : ℕ) : E (m+m) ≃ₗᵢ[ℝ] WithLp 2 (E m × E m) := by
  have he : Module.finrank ℝ (WithLp 2 (E m × E m)) = m+m := by
    rw [(WithLp.linearEquiv 2 ℝ (E m × E m)).finrank_eq]
    simp [Module.finrank_prod, E, finrank_euclideanSpace]
  rw [← he]
  exact (stdOrthonormalBasis ℝ (WithLp 2 (E m × E m))).repr.symm

def ds' (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r}

theorem ds'_closed (n : ℕ) (r : ℝ) : IsClosed (ds' n r) := by
  have he : ds' n r = (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i}) ∩
      {x : Fin n → ℝ | ∑ i, x i ≤ r} := by ext; simp [ds']
  rw [he]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (by fun_prop) continuous_const)

theorem ds'_vol_eq (n : ℕ) (r : ℝ) : volume (coordSimplex n r) = volume (ds' n r) :=
  (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage (ds'_closed n r).measurableSet.nullMeasurableSet

theorem ds'_scale (n : ℕ) {r : ℝ} (hr : 0 < r) :
    volume (ds' n r) = ENNReal.ofReal (r^n) * volume (ds' n 1) := by
  rw [← ds'_vol_eq, ← ds'_vol_eq, coordSimplex_eq_dilate hr, ← simplex_eq_coordSimplex]
  change volume (r • simplex n) = _
  rw [Measure.addHaar_smul_of_nonneg volume hr.le]
  simp [E, finrank_euclideanSpace]

theorem ds'_succ (n : ℕ) :
    (volume (ds' (n+1) 1)).toReal = (volume (ds' n 1)).toReal / (n+1 : ℝ) := by
  let B : Set (ℝ × (Fin n → ℝ)) := {p | 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧
    ∑ i, p.2 i ≤ 1 - p.1}
  have hB : MeasurableSet B := by
    have he : B = {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1} ∩
        ((⋂ i : Fin n, {p : ℝ × (Fin n → ℝ) | 0 ≤ p.2 i}) ∩
        {p : ℝ × (Fin n → ℝ) | ∑ i, p.2 i ≤ 1-p.1}) := by ext; simp [B]
    rw [he]
    apply MeasurableSet.inter (isClosed_le continuous_const continuous_fst).measurableSet
    apply MeasurableSet.inter (MeasurableSet.iInter fun i =>
      (isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)).measurableSet)
    exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have he : e ⁻¹' B = ds' (n+1) 1 := by
    ext x
    change (0 ≤ x 0 ∧ (∀ i : Fin n, 0 ≤ x ((0 : Fin (n+1)).succAbove i)) ∧
      ∑ i : Fin n, x ((0 : Fin (n+1)).succAbove i) ≤ 1-x 0) ↔
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1
    simp only [Fin.zero_succAbove, Fin.forall_fin_succ, Fin.sum_univ_succ]
    constructor
    · rintro ⟨h₀, hi, hs⟩
      exact ⟨⟨h₀, hi⟩, by linarith⟩
    · rintro ⟨⟨h₀, hi⟩, hs⟩
      exact ⟨h₀, hi, by linarith⟩
  have hv : volume (ds' (n+1) 1) = (volume.prod volume) B := by
    rw [← he]
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).measure_preimage
      hB.nullMeasurableSet
  rw [hv, Measure.prod_apply hB]
  let I := Icc (0 : ℝ) 1
  let f := fun s : ℝ => (1-s)^n
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by simp
  have hfib : (fun s : ℝ => volume ((Prod.mk s) ⁻¹' B)) =ᵐ[volume]
      I.indicator (fun s => ENNReal.ofReal (f s) * volume (ds' n 1)) := by
    filter_upwards [hne] with s hs
    by_cases h : s ∈ I
    · rw [indicator_of_mem h]
      have hset : (Prod.mk s) ⁻¹' B = ds' n (1-s) := by
        ext x
        change (0 ≤ s ∧ _) ↔ _
        simp [h.1, ds', B]
      rw [hset]
      exact ds'_scale n (sub_pos.mpr (lt_of_le_of_ne h.2 hs))
    · rw [indicator_of_notMem h]
      have hset : (Prod.mk s) ⁻¹' B = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        change 0 ≤ s ∧ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1-s at hx
        have hn := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hx.2.1 i)
        exact h ⟨hx.1, by linarith [hx.2.2]⟩
      simp [hset]
  rw [lintegral_congr_ae hfib, lintegral_indicator measurableSet_Icc]
  have hcont : Continuous f := by dsimp [f]; fun_prop
  rw [lintegral_mul_const _ (by fun_prop : Measurable fun s => ENNReal.ofReal (f s))]
  have hint : IntegrableOn f I := hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hnn : 0 ≤ᵐ[volume.restrict I] f := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
    exact pow_nonneg (sub_nonneg.mpr hx.2) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_mul]
  have hi : ∫ s in I, f s = 1 / (n+1 : ℝ) := by
    change ∫ s in Icc (0 : ℝ) 1, (1-s)^n = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ => s^n) 1, integral_pow]
    simp
  rw [hi, ENNReal.toReal_ofReal (by positivity)]
  ring

theorem simplex_volume' (n : ℕ) : bodyVolume (simplex n) = 1 / (n.factorial : ℝ) := by
  rw [simplex_eq_coordSimplex, bodyVolume, ds'_vol_eq]
  induction n with
  | zero =>
    have he : ds' 0 1 = Set.univ.pi (fun _ : Fin 0 => (univ : Set ℝ)) := by
      ext x
      simp [ds']
    rw [he, volume_pi, Measure.pi_pi]
    simp
  | succ n ih =>
    rw [ds'_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
```
