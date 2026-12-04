```lean
open Set Filter MeasureTheory Real intervalIntegral

abbrev RidgeXYZ := ℝ × (ℝ × ℝ)
abbrev RidgeE2 := EuclideanSpace ℝ (Fin 2)

def ridgeV (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]
def ridgeFrameXY (z : RidgeE2) : Space := ridgeV (z 0) (z 1) 0
def ridgePairE (p : ℝ × ℝ) : RidgeE2 :=
  WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)
noncomputable def ridgePhysical (z : RidgeXYZ) : Space :=
  ridgeV z.1 (Real.sqrt 2*z.2.1) (Real.sqrt 2*z.2.2)

def ridgeTetra : Set RidgeXYZ :=
  {z | 2*|z.2.1| ≤ 1+z.1 ∧ 2*|z.2.2| ≤ 1-z.1}

def ridgeBody : Set Space := ridgePhysical '' ridgeTetra

def ridgeTriangle : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc (-1:ℝ) 1 ∧ |p.2| ≤ Real.sqrt 2*(1+p.1)/2}

lemma ridgeTriangle_measurable : MeasurableSet ridgeTriangle := by
  change MeasurableSet ((Prod.fst ⁻¹' Icc (-1:ℝ) 1) ∩
    {p : ℝ × ℝ | |p.2| ≤ Real.sqrt 2*(1+p.1)/2})
  exact (measurable_fst measurableSet_Icc).inter (measurableSet_le (by fun_prop) (by fun_prop))

lemma ridgeTriangle_volume : volume ridgeTriangle = ENNReal.ofReal (2*Real.sqrt 2) := by
  let f := fun x : ℝ => Real.sqrt 2*(1+x)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hi : IntervalIntegrable f volume (-1) 1 := hc.intervalIntegrable _ _
  have hn : ∀ᵐ x ∂(volume.restrict (Ioc (-1:ℝ) 1)), 0 ≤ f x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := (-1:ℝ)) (b := 1))] with x hx
    exact mul_nonneg (Real.sqrt_nonneg _) (by linarith [hx.1])
  have hv : (∫ x in (-1:ℝ)..1, f x) = 2*Real.sqrt 2 := by
    have hC : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume (-1) 1 :=
      continuous_const.intervalIntegrable _ _
    have hI : IntervalIntegrable (fun x : ℝ => x) volume (-1) 1 :=
      continuous_id.intervalIntegrable _ _
    dsimp only [f]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hC hI]
    norm_num [intervalIntegral.integral_const, integral_id] <;> ring
  change ((volume : Measure ℝ).prod volume) ridgeTriangle = _
  rw [Measure.prod_apply ridgeTriangle_measurable]
  calc
    _ = ∫⁻ x : ℝ, (Ioc (-1:ℝ) 1).indicator (fun t => ENNReal.ofReal (f t)) x := by
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ Icc (-1:ℝ) 1
      · have he : Prod.mk x ⁻¹' ridgeTriangle =
            Icc (-(f x / 2)) (f x / 2) := by
          ext t
          change (x ∈ Icc (-1:ℝ) 1 ∧ |t| ≤ f x/2) ↔ _
          rw [and_iff_right hx, abs_le]
          rfl
        rw [he, Real.volume_Icc, show f x/2 - -(f x/2) = f x by ring]
        rcases eq_or_lt_of_le hx.1 with h | h
        · subst x
          norm_num [f, Set.indicator_of_notMem]
        · rw [Set.indicator_of_mem (show x ∈ Ioc (-1:ℝ) 1 from ⟨h,hx.2⟩)]
      · have he : Prod.mk x ⁻¹' ridgeTriangle = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr (fun _ ht => hx ht.1)
        have hn' : x ∉ Ioc (-1:ℝ) 1 := fun h => hx ⟨h.1.le,h.2⟩
        simp [he,hn']
    _ = ENNReal.ofReal (∫ x in (-1:ℝ)..1, f x) := by
      rw [lintegral_indicator measurableSet_Ioc,
        intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      exact (ofReal_integral_eq_lintegral_ofReal hi.1 hn).symm
    _ = _ := by rw [hv]

lemma ridgeV_inner (x y z X Y Z : ℝ) :
    inner ℝ (ridgeV x y z) (ridgeV X Y Z) = x*X+y*Y+z*Z := by
  simp [ridgeV, PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
  ring

lemma ridgeBody_shadow_subset :
    projection (ridgeV 0 0 1) '' ridgeBody ⊆
      ridgeFrameXY '' ((fun z : RidgeE2 => (z 0,z 1)) ⁻¹' ridgeTriangle) := by
  rintro _ ⟨_,⟨⟨x,s,w⟩,ht,rfl⟩,rfl⟩
  obtain ⟨hs,hw⟩ : 2*|s| ≤ 1+x ∧ 2*|w| ≤ 1-x := ht
  refine ⟨ridgePairE (x,Real.sqrt 2*s),?_,?_⟩
  · change x ∈ Icc (-1:ℝ) 1 ∧ |Real.sqrt 2*s| ≤ Real.sqrt 2*(1+x)/2
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine ⟨⟨by linarith [abs_nonneg s],by linarith [abs_nonneg w]⟩,?_⟩
    linarith only [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg 2)]
  · change ridgeV x (Real.sqrt 2*s) 0 =
      projection (ridgeV 0 0 1) (ridgeV x (Real.sqrt 2*s) (Real.sqrt 2*w))
    simp only [projection,ridgeV_inner,zero_mul,one_mul,zero_add]
    ext i
    fin_cases i <;> simp [ridgeV]

lemma ridgeBody_minShadow
    (hplane : ∀ E : Set RidgeE2,
      Measure.euclideanHausdorffMeasure 2 (ridgeFrameXY '' E) = volume E) :
    minShadowArea ridgeBody ≤ 2*Real.sqrt 2 := by
  have hunit : ‖ridgeV 0 0 1‖ = 1 := by
    simp [ridgeV, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
  have hi : minShadowArea ridgeBody ≤ shadowArea ridgeBody (ridgeV 0 0 1) := by
    apply csInf_le
    · exact ⟨0,by rintro _ ⟨u,_,rfl⟩; exact ENNReal.toReal_nonneg⟩
    · exact ⟨ridgeV 0 0 1,hunit,rfl⟩
  apply hi.trans
  have hp : MeasurePreserving (fun z : RidgeE2 => (z 0,z 1)) volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have H := measure_mono (μ := Measure.euclideanHausdorffMeasure 2) ridgeBody_shadow_subset
  rw [hplane, ← Measure.map_apply hp.measurable ridgeTriangle_measurable,
    hp.map_eq,ridgeTriangle_volume] at H
  change (Measure.euclideanHausdorffMeasure 2 _).toReal ≤ _
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ 2*Real.sqrt 2 by positivity)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top H
```
