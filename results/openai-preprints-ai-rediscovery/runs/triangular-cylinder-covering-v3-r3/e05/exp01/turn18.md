```lean
noncomputable def sheetVec (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]
noncomputable def sheetTet : Set Space :=
  {z | |z 1| ≤ Real.sqrt 2*((1+z 0)/2) ∧ |z 2| ≤ Real.sqrt 2*((1-z 0)/2)}
noncomputable def sheetDomain : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (z.1-1) (1-z.1)}

lemma sheetDomain_measurable : MeasurableSet sheetDomain := by
  change MeasurableSet
    (((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Icc 0 1) ∩
      ({z : ℝ × ℝ | z.1-1 ≤ z.2} ∩ {z : ℝ × ℝ | z.2 ≤ 1-z.1}))
  exact (measurable_fst measurableSet_Icc).inter
    ((measurableSet_le (by fun_prop) measurable_snd).inter
     (measurableSet_le measurable_snd (by fun_prop)))

open scoped Interval in
lemma sheetDomain_volume : volume sheetDomain = 1 := by
  classical
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_apply sheetDomain_measurable]
  have hsec (t : ℝ) : volume (Prod.mk t ⁻¹' sheetDomain) =
      (Icc (0:ℝ) 1).indicator (fun y => ENNReal.ofReal (2-2*y)) t := by
    by_cases h : t ∈ Icc (0:ℝ) 1
    · have hset : Prod.mk t ⁻¹' sheetDomain = Icc (t-1) (1-t) := by
        ext x
        change (t ∈ Icc (0:ℝ) 1 ∧ x ∈ Icc (t-1) (1-t)) ↔ _
        exact and_iff_right h
      rw [hset,Real.volume_Icc,Set.indicator_of_mem h]
      congr 1
      ring
    · have hset : Prod.mk t ⁻¹' sheetDomain = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact h hx.1
      simp [hset,h]
  simp_rw [hsec]
  rw [lintegral_indicator measurableSet_Icc,
    ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := 1))]
  have hlin : IntervalIntegrable (fun t : ℝ => 2-2*t) volume 0 1 :=
    (show Continuous (fun t : ℝ => 2-2*t) by fun_prop).intervalIntegrable _ _
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun t : ℝ => 2-2*t) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc]
      with t ht
    change 0 ≤ 2-2*t
    linarith [ht.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hlin.1 hpos,
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have he : (∫ t : ℝ in 0..1, 2-2*t) = 1 := by
    have hc : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 1 :=
      continuous_const.intervalIntegrable _ _
    have hm : IntervalIntegrable (fun t : ℝ => 2*t) volume 0 1 :=
      (show Continuous (fun t : ℝ => 2*t) by fun_prop).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hc hm,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_id]
    norm_num
  simp [he]

lemma sheetTet_minShadow_upper : minShadowArea sheetTet ≤ 2*Real.sqrt 2 := by
  let r := Real.sqrt 2
  have hr : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  let u := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u]
  have hInf : minShadowArea sheetTet ≤ shadowArea sheetTet u := by
    apply csInf_le _ (show ∃ v : Space, ‖v‖ = 1 ∧ shadowArea sheetTet u = shadowArea sheetTet v
      from ⟨u,hu,rfl⟩)
    exact ⟨0,by rintro _ ⟨v,_,rfl⟩; exact ENNReal.toReal_nonneg⟩
  apply hInf.trans
  let C := (fun z : ℝ × ℝ => (z.1/2+1/2,z.2/r)) ⁻¹' sheetDomain
  have hC : MeasurableSet C := MeasurableSet.preimage sheetDomain_measurable (by fun_prop)
  have hmC : volume C = ENNReal.ofReal (2*r) := by
    let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
      (((2:ℝ)⁻¹ • LinearMap.fst ℝ ℝ ℝ).prod (r⁻¹ • LinearMap.snd ℝ ℝ ℝ))
    have hdet : LinearMap.det L = (2*r)⁻¹ := by
      rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply,Module.Basis.finTwoProd,L,LinearEquiv.finTwoArrow,mul_comm]
    have hC' : C = L ⁻¹' ((fun z => z+((1/2:ℝ),(0:ℝ))) ⁻¹' sheetDomain) := by
      ext ⟨x,y⟩
      change ((x/2+1/2,y/r) ∈ sheetDomain) ↔ ((2:ℝ)⁻¹*x+1/2,r⁻¹*y+0) ∈ sheetDomain
      simp [div_eq_mul_inv,mul_comm]
    rw [hC',Measure.addHaar_preimage_linearMap volume (by rw [hdet]; positivity),
      hdet,measure_preimage_add_right,sheetDomain_volume,inv_inv,abs_of_pos (by positivity),mul_one]
  let p : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun z => (z 0,z 1)
  have hp : MeasurePreserving p volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  let G : EuclideanSpace ℝ (Fin 2) → Space := fun z => sheetVec (z 0) 0 (z 1)
  have hG : Isometry G := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    congr 1
    simp [G,sheetVec,Fin.sum_univ_succ,PiLp.sub_apply]
  have hsub : projection u '' sheetTet ⊆ G '' (p ⁻¹' C) := by
    rintro _ ⟨z,⟨hs,hw⟩,rfl⟩
    change |z 1| ≤ r*((1+z 0)/2) at hs
    change |z 2| ≤ r*((1-z 0)/2) at hw
    have hx₀ : 0 ≤ (1+z 0)/2 := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hs) hr
    have hx₁ : 0 ≤ (1-z 0)/2 := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hw) hr
    refine ⟨WithLp.toLp 2 ![z 0,z 2],?_,?_⟩
    · change (0 ≤ z 0/2+1/2 ∧ z 0/2+1/2 ≤ 1) ∧
        z 0/2+1/2-1 ≤ z 2/r ∧ z 2/r ≤ 1-(z 0/2+1/2)
      obtain ⟨hl,hh⟩ := abs_le.mp hw
      refine ⟨⟨by linarith, by linarith⟩,(le_div_iff₀ hr).mpr ?_,(div_le_iff₀ hr).mpr ?_⟩ <;>
        linarith
    · ext i
      fin_cases i <;>
        simp [G,sheetVec,projection,u,EuclideanSpace.inner_single_left,
          EuclideanSpace.single_apply,PiLp.sub_apply]
  have H := measure_mono (μ := Measure.euclideanHausdorffMeasure 2) hsub
  rw [hG.euclideanHausdorffMeasure_image,EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    hp.measure_preimage hC.nullMeasurableSet,hmC] at H
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq
    (ENNReal.toReal_ofReal (by positivity))
```
