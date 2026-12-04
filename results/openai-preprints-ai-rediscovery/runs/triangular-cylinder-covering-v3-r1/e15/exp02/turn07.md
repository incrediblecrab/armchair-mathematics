```lean
theorem needle_centered_layer_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (d : Ω → ℝ) (hd : Measurable d)
    (hr : ∀ x, d x ∈ Icc 0 1) {k : ℝ} (hk : 0 < k)
    (hcap : ∀ l ∈ Icc (0 : ℝ) 1, μ.real {x | d x ≤ l} ≤
      l / Real.sqrt (k^2+l^2)) :
    (∫ x, 1-(d x)^2 ∂μ) ≤ ∫ l : ℝ in 0..1, 2*l^2/Real.sqrt (k^2+l^2) := by
  classical
  let ν : Measure ℝ := volume.restrict (Icc 0 1)
  letI : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩
  let F (x : Ω) (l : ℝ) := (Icc (d x) 1).indicator (fun y : ℝ => 2*y) l
  let B : Set (Ω × ℝ) := {p | d p.1 ≤ p.2 ∧ p.2 ≤ 1}
  have hB : MeasurableSet B :=
    (measurableSet_le (hd.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have he : Function.uncurry F = B.indicator (fun p : Ω × ℝ => 2*p.2) := by
    funext p
    simp [F, B, Function.uncurry, Set.indicator, Set.mem_Icc]
  have hm : Measurable (Function.uncurry F) := he ▸
    (measurable_const.mul measurable_snd).indicator hB
  have hi : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply (integrable_const (2 : ℝ)).mono' hm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro p
    change ‖(Icc (d p.1) 1).indicator (fun y : ℝ => 2*y) p.2‖ ≤ 2
    by_cases h : p.2 ∈ Icc (d p.1) 1
    · have hp : 0 ≤ 2*p.2 := mul_nonneg (by norm_num) ((hr p.1).1.trans h.1)
      rw [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg hp]
      linarith only [h.2]
    · simp [indicator_of_notMem h]
  have hleft (x : Ω) : (∫ l, F x l ∂ν) = 1-(d x)^2 := by
    have hs : Icc (d x) 1 ⊆ Icc 0 1 := fun z hz => ⟨(hr x).1.trans hz.1,hz.2⟩
    change (∫ l, (Icc (d x) 1).indicator (fun y : ℝ => 2*y) l
      ∂volume.restrict (Icc 0 1)) = _
    rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr hs, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (hr x).2]
    have he' (z : ℝ) : HasDerivAt (fun y : ℝ => y^2) (2*z) z := by
      convert (hasDerivAt_id z).pow 2 using 1 <;> first | (funext y; rfl) | simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => he' z)
      ((show Continuous (fun y : ℝ => 2*y) by fun_prop).intervalIntegrable _ _)]
    norm_num
  have hright (l : ℝ) (hl : l ∈ Icc 0 1) :
      (∫ x, F x l ∂μ) ≤ 2*l^2/Real.sqrt (k^2+l^2) := by
    have hset : MeasurableSet {x | d x ≤ l} := measurableSet_le hd measurable_const
    calc
      _ = ∫ x, ({x | d x ≤ l} : Set Ω).indicator (fun _ => 2*l) x ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          by_cases h : d x ≤ l <;> simp [F, Set.indicator, h, hl.2]
      _ = μ.real {x | d x ≤ l} * (2*l) := by
        rw [integral_indicator hset, setIntegral_const, smul_eq_mul]
      _ ≤ (l/Real.sqrt (k^2+l^2))*(2*l) :=
        mul_le_mul_of_nonneg_right (hcap l hl) (mul_nonneg (by norm_num) hl.1)
      _ = _ := by ring
  have hC : Continuous (fun l : ℝ => 2*l^2/Real.sqrt (k^2+l^2)) :=
    (show Continuous (fun l : ℝ => 2*l^2) by fun_prop).div
      (show Continuous (fun l : ℝ => Real.sqrt (k^2+l^2)) by fun_prop)
      (fun l => (Real.sqrt_pos.mpr (by positivity : 0 < k^2+l^2)).ne')
  have hsI : Integrable (fun l => ∫ x, F x l ∂μ) ν := hi.swap.integral_prod_left
  have hle : (fun l => ∫ x, F x l ∂μ) ≤ᵐ[ν] (fun l => 2*l^2/Real.sqrt (k^2+l^2)) :=
    (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))).mono hright
  calc
    _ = ∫ x, ∫ l, F x l ∂ν ∂μ := by simp_rw [hleft]
    _ = ∫ l, ∫ x, F x l ∂μ ∂ν := integral_integral_swap hi
    _ ≤ ∫ l, 2*l^2/Real.sqrt (k^2+l^2) ∂ν :=
      integral_mono_ae hsI hC.continuousOn.integrableOn_Icc hle
    _ = _ := by
      dsimp only [ν]
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]

theorem needle_log_defect_bounds {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) :
    let D := Real.sqrt (1+k^2)
    let L := Real.log (1/k)
    let F := D-k^2*Real.log ((1+D)/k)
    k^2*(L-1) ≤ 1-D*F ∧ 1-D*F ≤ k^2*(L+2*k) := by
  intro D L F
  have hDsq : D^2 = 1+k^2 := Real.sq_sqrt (by positivity)
  have hD : 1 ≤ D := calc
    (1 : ℝ) = Real.sqrt 1 := by norm_num
    _ ≤ D := Real.sqrt_le_sqrt (by linarith only [sq_nonneg k])
  have hd0 : 0 ≤ D := zero_le_one.trans hD
  have hden : 0 < 1+D := by linarith
  have hbig : 1 ≤ 1/k := (le_div_iff₀ hk).2 (by simpa using hk1)
  have hL : 0 ≤ L := Real.log_nonneg hbig
  have hL' : L ≤ 1/k := (Real.log_le_sub_one_of_pos (by positivity : 0 < 1/k)).trans
    (by linarith)
  have hadd : Real.log ((1+D)/k) = Real.log (1+D)+L := by
    dsimp only [L]
    rw [Real.log_div hden.ne' hk.ne', Real.log_div one_ne_zero hk.ne', Real.log_one]
    ring
  have hlog : 0 ≤ Real.log (1+D) := Real.log_nonneg (by linarith)
  have hlog' : Real.log (1+D) ≤ D := by
    linarith only [Real.log_le_sub_one_of_pos hden]
  have hdiff : D-1 ≤ k^2 := by
    nlinarith only [mul_nonneg hd0 (sub_nonneg.mpr hD), hDsq]
  have herr : (D-1)*L ≤ k := calc
    _ ≤ k^2*L := mul_le_mul_of_nonneg_right hdiff hL
    _ ≤ k^2*(1/k) := mul_le_mul_of_nonneg_left hL' (sq_nonneg k)
    _ = k := by field_simp
  have hgap : 1-D*F = k^2*(D*(Real.log (1+D)+L)-1) := by
    dsimp only [F]
    rw [hadd]
    nlinarith only [hDsq]
  rw [hgap]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg k)
    nlinarith only [mul_nonneg hd0 hlog, mul_nonneg (sub_nonneg.mpr hD) hL]
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg k)
    nlinarith only [mul_le_mul_of_nonneg_left hlog' hd0, hDsq, herr,
      mul_nonneg hk.le (sub_nonneg.mpr hk1)]
```
