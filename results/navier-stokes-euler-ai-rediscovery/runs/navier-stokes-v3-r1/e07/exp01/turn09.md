```lean
open MeasureTheory Filter Set
open scoped Topology

private abbrev PressureSpace := EuclideanSpace ℝ (Fin 3)

private theorem remote_kernel_bound {x y : PressureSpace} {R C k : ℝ}
    (hR : 1 ≤ R) (hx : ‖x‖ ≤ R/2) (hy : R ≤ ‖y‖)
    (hk : |k| * ‖x-y‖^3 ≤ C) :
    |k| ≤ (32*C/R) * ((1 + ‖y‖)^2)⁻¹ := by
  have hd := norm_sub_norm_le y x
  rw [norm_sub_rev] at hd
  have hdist : ‖y‖ ≤ 2*‖x-y‖ := by linarith
  have hgeom : R*(1 + ‖y‖)^2 ≤ 32*‖x-y‖^3 := calc
    _ ≤ ‖y‖*(2*‖y‖)^2 :=
      mul_le_mul hy (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (sq_nonneg _) (norm_nonneg y)
    _ = 4*‖y‖^3 := by ring
    _ ≤ 4*(2*‖x-y‖)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdist 3) (by norm_num)
    _ = _ := by ring
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ (by linarith : 0 < R)]
  nlinarith only [mul_le_mul_of_nonneg_left hgeom (abs_nonneg k), hk]

private theorem remote_weight_integrable :
    Integrable (fun y : PressureSpace => (((1 + ‖y‖)^2)⁻¹)^2) := by
  have hi : Integrable (fun y : PressureSpace => (1 + ‖y‖)^(-(4 : ℝ))) :=
    integrable_one_add_norm (by norm_num [PressureSpace])
  refine hi.congr (Eventually.of_forall fun y => ?_)
  change (1 + ‖y‖)^(-(4 : ℝ)) = (((1 + ‖y‖)^2)⁻¹)^2
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, inv_pow, ← pow_mul]

theorem pressure_remote_tail {x : PressureSpace} {R C : ℝ}
    (hR : 1 ≤ R) (hx : ‖x‖ ≤ R/2) (hC : 0 ≤ C)
    (A B k g : PressureSpace → ℝ)
    (hA : Integrable (fun y => A y^4)) (hB : Integrable (fun y => B y^2))
    (hg : AEStronglyMeasurable g volume)
    (hk : ∀ y, R ≤ ‖y‖ → |k y| * ‖x-y‖^3 ≤ C)
    (hprod : ∀ y, R ≤ ‖y‖ → ‖g y‖ ≤ |k y| * (A y + B y)^2) :
    ‖∫ y in {y | R ≤ ‖y‖}, g y‖ ≤
      (32*C/R) * ∫ y, (((1 + ‖y‖)^2)⁻¹)^2 + A y^4 + 2*B y^2 := by
  let s := {y : PressureSpace | R ≤ ‖y‖}
  let w (y : PressureSpace) : ℝ := ((1 + ‖y‖)^2)⁻¹
  let m (y : PressureSpace) := (32*C/R)*(w y^2 + A y^4 + 2*B y^2)
  have hc : 0 ≤ 32*C/R := div_nonneg (by positivity) (by linarith)
  have hm : Integrable m :=
    ((remote_weight_integrable.add hA).add (hB.const_mul 2)).const_mul _
  have hs : MeasurableSet s := measurableSet_le measurable_const continuous_norm.measurable
  have hdom : ∀ᵐ y ∂volume.restrict s, ‖g y‖ ≤ m y := by
    filter_upwards [ae_restrict_mem (μ := volume) hs] with y hy
    have hy' : R ≤ ‖y‖ := hy
    have hw₀ : 0 ≤ w y := by dsimp [w]; positivity
    have hw₁ : w y ≤ 1 := by
      change ((1 + ‖y‖)^2)⁻¹ ≤ 1
      apply inv_le_one_of_one_le₀
      nlinarith only [norm_nonneg y, sq_nonneg ‖y‖]
    have hsq : w y * (A y + B y)^2 ≤ w y^2 + A y^4 + 2*B y^2 := by
      nlinarith only [mul_nonneg hw₀ (sq_nonneg (A y - B y)), sq_nonneg (w y - A y^2),
        mul_le_mul_of_nonneg_right hw₁ (sq_nonneg (B y))]
    calc
      ‖g y‖ ≤ |k y| * (A y + B y)^2 := hprod y hy'
      _ ≤ ((32*C/R)*w y) * (A y + B y)^2 :=
        mul_le_mul_of_nonneg_right (remote_kernel_bound hR hx hy' (hk y hy')) (sq_nonneg _)
      _ = (32*C/R)*(w y * (A y + B y)^2) := mul_assoc _ _ _
      _ ≤ m y := mul_le_mul_of_nonneg_left hsq hc
  have hi : Integrable g (volume.restrict s) := hm.integrableOn.mono' hg.restrict hdom
  calc
    _ ≤ ∫ y in s, ‖g y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in s, m y := integral_mono_ae hi.norm hm.integrableOn hdom
    _ ≤ ∫ y, m y := setIntegral_le_integral hm (Eventually.of_forall fun y => by
      dsimp [m]; exact mul_nonneg hc (by positivity))
    _ = _ := by unfold m w; rw [integral_const_mul]

theorem transfer_terminal_test_trace
    {F : ℕ → ℝ → ℝ} {U ω : ℝ → ℝ}
    (hU : ∀ t ∈ Ioo (-1 : ℝ) 0, Tendsto (fun n => F n t) atTop (𝓝 (U t)))
    (hend : Tendsto (fun n => F n 0) atTop (𝓝 0))
    (hmod : ∀ t ∈ Ioo (-1 : ℝ) 0, ∀ᶠ n in atTop, |F n t - F n 0| ≤ ω t)
    (hω : Tendsto ω (𝓝[<] 0) (𝓝 0)) :
    Tendsto U (𝓝[<] 0) (𝓝 0) := by
  have hpoint (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 0) : |U t| ≤ ω t := by
    have h := le_of_tendsto ((hU t ht).sub hend).abs (hmod t ht)
    simpa only [sub_zero] using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlo : Ioi (-1 : ℝ) ∈ 𝓝[<] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [hlo, self_mem_nhdsWithin, hω.eventually_lt_const hε] with t hl hr he
  simpa only [Real.dist_eq, sub_zero] using (hpoint t ⟨hl, hr⟩).trans_lt he

#check MeasureTheory.integral_comp_smul
#check MeasureTheory.integral_add_left_eq_self
#check MeasureTheory.Measure.addHaar_smul
```
