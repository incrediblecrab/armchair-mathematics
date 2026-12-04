```lean
open MeasureTheory Set

theorem strain_line_mass_between {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {g g' : ℝ → H} {a x b : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (hd : ∀ t, HasDerivAt g (g' t) t) (hc' : Continuous g')
    (hi : Integrable fun t => ‖g t‖ * ‖g' t‖) :
    ‖g x‖^2 ≤ (‖g a‖^2 + ‖g b‖^2) / 2 + ∫ t, ‖g t‖ * ‖g' t‖ := by
  let q := fun t => inner ℝ (g t) (g t)
  let dq := fun t => inner ℝ (g t) (g' t) + inner ℝ (g' t) (g t)
  let m := fun t => ‖g t‖ * ‖g' t‖
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hcd : Continuous dq := by dsimp [dq]; fun_prop
  have hcm : Continuous m := hc.norm.mul hc'.norm
  have hder (t : ℝ) : HasDerivAt q (dq t) t := HasDerivAt.inner ℝ (hd t) (hd t)
  have bd (t : ℝ) : |dq t| ≤ 2 * m t := calc
    _ ≤ |inner ℝ (g t) (g' t)| + |inner ℝ (g' t) (g t)| := abs_add_le _ _
    _ ≤ ‖g t‖ * ‖g' t‖ + ‖g' t‖ * ‖g t‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ = _ := by dsimp [m]; ring
  have half (l r : ℝ) (hlr : l ≤ r) :
      |q r - q l| ≤ 2 * ∫ t in l..r, m t := by
    have ftc : (∫ t in l..r, dq t) = q r - q l :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
        (hcd.intervalIntegrable _ _)
    calc
      _ = |∫ t in l..r, dq t| := by rw [ftc]
      _ ≤ ∫ t in l..r, |dq t| := by
        simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm (f := dq) hlr)
      _ ≤ ∫ t in l..r, 2 * m t := intervalIntegral.integral_mono_on hlr
        (hcd.abs.intervalIntegrable _ _)
        ((continuous_const.mul hcm).intervalIntegrable _ _) (fun t _ => bd t)
      _ = _ := intervalIntegral.integral_const_mul _ _
  have L := (le_abs_self (q x - q a)).trans (half a x hax)
  have R := (neg_le_abs (q b - q x)).trans (half x b hxb)
  simp only [q, real_inner_self_eq_norm_sq] at L R
  have adj : (∫ t in a..x, m t) + (∫ t in x..b, m t) = ∫ t in a..b, m t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcm.intervalIntegrable a x) (hcm.intervalIntegrable x b)
  have hab : (∫ t in a..b, m t) ≤ ∫ t, m t := by
    rw [intervalIntegral.integral_of_le (hax.trans hxb)]
    exact setIntegral_le_integral hi
      (Filter.Eventually.of_forall fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  change ‖g x‖^2 ≤ (‖g a‖^2 + ‖g b‖^2) / 2 + ∫ t, m t
  linarith only [L, R, adj, hab]

theorem strain_layer_fubini {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {D : Set (α × ℝ)} (hD : MeasurableSet D) {U M : α × ℝ → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hu : Integrable U (μ.prod volume)) (hm : Integrable M (μ.prod volume))
    (hm0 : ∀ w, 0 ≤ M w)
    (hw : ∀ᵐ z ∂μ, volume (Prod.mk z ⁻¹' D) ≤ ENNReal.ofReal d)
    (hline : ∀ᵐ z ∂μ, ∀ t, (z,t) ∈ D → U (z,t) ≤ ∫ r, M (z,r)) :
    (∫ w in D, U w ∂μ.prod volume) ≤ d * ∫ w, M w ∂μ.prod volume := by
  classical
  have hud := hu.indicator hD
  calc
    _ = ∫ z, ∫ t, D.indicator U (z,t) ∂volume ∂μ := by
      rw [← integral_indicator hD, integral_prod _ hud]
    _ ≤ ∫ z, d * (∫ t, M (z,t)) ∂μ := by
      apply integral_mono_ae hud.integral_prod_left (hm.integral_prod_left.const_mul d)
      filter_upwards [hw, hline, hu.prod_right_ae] with z hz hlinez huz
      let E := Prod.mk z ⁻¹' D
      have hE : MeasurableSet E := hD.preimage (by fun_prop)
      have hfin : volume E < ⊤ := lt_of_le_of_lt hz ENNReal.ofReal_lt_top
      letI : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hfin⟩
      have hsize : volume.real E ≤ d :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hz).trans_eq (ENNReal.toReal_ofReal hd)
      let I := ∫ r, M (z,r)
      have hI : 0 ≤ I := integral_nonneg fun r => hm0 (z,r)
      change (∫ t, E.indicator (fun r => U (z,r)) t) ≤ d * I
      rw [integral_indicator hE]
      calc
        _ ≤ ∫ _ : ℝ in E, I :=
          setIntegral_mono_on huz.integrableOn (integrable_const I) hE (fun t ht => hlinez t ht)
        _ = volume.real E * I := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ d * I := mul_le_mul_of_nonneg_right hsize hI
    _ = _ := by rw [integral_const_mul, ← integral_prod _ hm]

example : (2 : ℝ).HolderConjugate 2 := by exact?
#check Real.sqrt_eq_rpow
#check Filter.eventually_le_atBot
#check Filter.eventually_ge_atTop
#check MeasureTheory.eLpNorm_mono_ae
```
