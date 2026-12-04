```lean
noncomputable def sweepKernel (F : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.pi * Real.sqrt F)⁻¹)

theorem sweepKernel_quadratic (H Q z : ℝ) (hQ : 0 < Q) :
    (∫⁻ x : ℝ, sweepKernel (H-Q*(x-z)^2)) =
      if 0 < H then ENNReal.ofReal (Real.sqrt Q)⁻¹ else 0 := by
  by_cases hH : 0 < H
  swap
  · have hh (x : ℝ) : H-Q*(x-z)^2 ≤ 0 := by
      linarith only [le_of_not_gt hH,mul_nonneg hQ.le (sq_nonneg (x-z))]
    simp [sweepKernel,Real.sqrt_eq_zero_of_nonpos (hh _),hH]
  rw [if_pos hH]
  let R := Real.sqrt (H/Q)
  have hR : 0 < R := Real.sqrt_pos.mpr (div_pos hH hQ)
  have hQR : H=Q*R^2 := by
    have H' : R^2=H/Q := Real.sq_sqrt (div_pos hH hQ).le
    linarith only [(eq_div_iff hQ.ne').mp H']
  let I := Ioo (-(Real.pi/2)) (Real.pi/2)
  let J := Ioo (z-R) (z+R)
  let f := fun s : ℝ => z+R*Real.sin s
  have deriv (s : ℝ) (_ : s ∈ I) : HasDerivWithinAt f (R*Real.cos s) I s :=
    (((Real.hasDerivAt_sin s).const_mul R).const_add z).hasDerivWithinAt
  have inj : InjOn f I := by
    intro s hs t ht he
    have HH : R*(Real.sin s-Real.sin t)=0 := by
      change z+R*Real.sin s=z+R*Real.sin t at he
      linarith only [he]
    exact Real.strictMonoOn_sin.injOn ⟨hs.1.le,hs.2.le⟩ ⟨ht.1.le,ht.2.le⟩
      (sub_eq_zero.mp ((mul_eq_zero.mp HH).resolve_left hR.ne'))
  have image : f '' I=J := by
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      have hl := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (le_refl (-(Real.pi/2))) hs.2.le hs.1
      have hr := Real.sin_lt_sin_of_lt_of_le_pi_div_two hs.1.le
        (le_refl (Real.pi/2)) hs.2
      rw [Real.sin_neg,Real.sin_pi_div_two] at hl
      rw [Real.sin_pi_div_two] at hr
      exact ⟨by dsimp only [f]; linarith only [mul_lt_mul_of_pos_left hl hR],
        by dsimp only [f]; linarith only [mul_lt_mul_of_pos_left hr hR]⟩
    · rintro ⟨hl,hr⟩
      let v := (x-z)/R
      have hvl : -1 < v := (lt_div_iff₀ hR).mpr (by linarith only [hl])
      have hvr : v < 1 := (div_lt_iff₀ hR).mpr (by linarith only [hr])
      refine ⟨Real.arcsin v,⟨Real.neg_pi_div_two_lt_arcsin.mpr hvl,
        Real.arcsin_lt_pi_div_two.mpr hvr⟩,?_⟩
      dsimp only [f]
      rw [Real.sin_arcsin hvl.le hvr.le]
      linarith only [div_mul_cancel₀ (x-z) hR.ne']
  let g := fun x : ℝ => sweepKernel (H-Q*(x-z)^2)
  have support_eq (x : ℝ) : J.indicator g x=g x := by
    by_cases hx : x ∈ J
    · exact indicator_of_mem hx _
    · have hsq : R^2 ≤ (x-z)^2 := by
        by_cases hl : z-R < x
        · have hh := le_of_not_gt (fun h => hx ⟨hl,h⟩)
          exact pow_le_pow_left₀ hR.le (by linarith only [hh]) 2
        · have hh := le_of_not_gt hl
          nlinarith only [pow_le_pow_left₀ hR.le (show R ≤ z-x by linarith only [hh]) 2]
      have hnon : H-Q*(x-z)^2 ≤ 0 := by
        linarith only [hQR,mul_le_mul_of_nonneg_left hsq hQ.le]
      simp [indicator_of_notMem hx,g,sweepKernel,Real.sqrt_eq_zero_of_nonpos hnon]
  have hsimp (s : ℝ) (hs : s ∈ I) :
      ENNReal.ofReal |R*Real.cos s| * g (f s) =
        ENNReal.ofReal ((Real.pi*Real.sqrt Q)⁻¹) := by
    have hc : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo hs
    have hrc := mul_pos hR hc
    have he : H-Q*(f s-z)^2=Q*(R*Real.cos s)^2 := by
      dsimp only [f]
      linear_combination hQR - (Q*R^2)*(Real.sin_sq_add_cos_sq s)
    dsimp only [g,sweepKernel]
    rw [he,Real.sqrt_mul hQ.le,Real.sqrt_sq hrc.le,abs_of_pos hrc,
      ← ENNReal.ofReal_mul hrc.le]
    congr 1
    field_simp [Real.pi_ne_zero,(Real.sqrt_pos.mpr hQ).ne',hrc.ne',hR.ne',hc.ne']
  change (∫⁻ x, g x) = _
  calc
    _ = ∫⁻ x in J, g x := by
      rw [← lintegral_indicator (show MeasurableSet J from measurableSet_Ioo)]
      exact lintegral_congr fun x => (support_eq x).symm
    _ = ∫⁻ s in I, ENNReal.ofReal |R*Real.cos s| * g (f s) := by
      rw [← image]
      exact lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo deriv inj g
    _ = ∫⁻ _ : ℝ in I, ENNReal.ofReal ((Real.pi*Real.sqrt Q)⁻¹) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume)
        (show MeasurableSet I from measurableSet_Ioo)] with s hs
      exact hsimp s hs
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ]
      dsimp only [I]
      rw [Real.volume_Ioo,show Real.pi/2 - -(Real.pi/2) = Real.pi by ring,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [Real.pi_ne_zero,(Real.sqrt_pos.mpr hQ).ne']
```
