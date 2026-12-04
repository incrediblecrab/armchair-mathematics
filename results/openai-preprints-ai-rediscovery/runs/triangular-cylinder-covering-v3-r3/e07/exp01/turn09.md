```lean
open Set MeasureTheory

abbrev RidgeE2 := EuclideanSpace ℝ (Fin 2)

def ridgePairE (p : ℝ × ℝ) : RidgeE2 :=
  WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)

lemma ridgePairE_preserving :
    MeasurePreserving ridgePairE volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

lemma ridgePairE_zero (p : ℝ × ℝ) : ridgePairE p 0 = p.1 := by rfl
lemma ridgePairE_one (p : ℝ × ℝ) : ridgePairE p 1 = p.2 := by rfl

lemma ridgePlane_rescale {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    volume ((fun p : ℝ × ℝ => (a*p.1,b*p.2)) ⁻¹' E) =
      (ENNReal.ofReal |b⁻¹| * ENNReal.ofReal |a⁻¹|) * volume E := by
  let f := fun t : ℝ => volume ((Prod.mk t) ⁻¹' E)
  have hf : Measurable f := measurable_measure_prodMk_left hE
  have hm : Measurable (fun p : ℝ × ℝ => (a*p.1,b*p.2)) := by fun_prop
  change ((volume : Measure ℝ).prod volume) _ = _ * ((volume : Measure ℝ).prod volume) E
  rw [Measure.prod_apply (hm hE), Measure.prod_apply hE]
  calc
    _ = ∫⁻ t : ℝ, ENNReal.ofReal |b⁻¹| * f (a*t) := by
      apply lintegral_congr
      intro t
      exact Real.volume_preimage_mul_left hb ((Prod.mk (a*t)) ⁻¹' E)
    _ = ENNReal.ofReal |b⁻¹| * ∫⁻ t : ℝ, f (a*t) := by
      have h : Measurable (fun t : ℝ => f (a*t)) :=
        hf.comp (by fun_prop : Measurable (fun t : ℝ => a*t))
      exact lintegral_const_mul _ h
    _ = _ := by
      rw [← lintegral_map hf (by fun_prop : Measurable (fun t : ℝ => a*t)),
        Real.map_volume_mul_left ha, lintegral_smul_measure]
      simp only [smul_eq_mul, mul_assoc, f]

lemma ridgeIsometry_area (F : RidgeE2 → Space)
    (hF : Isometry F) (E : Set RidgeE2) :
    Measure.euclideanHausdorffMeasure 2 (F '' E) = volume E := by
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
  unfold Measure.euclideanHausdorffMeasure
  simp only [smul_apply]
  rw [hF.hausdorffMeasure_image (Or.inl (by positivity)) E]

lemma ridgeFrame_base_cost {F : RidgeE2 → Space} (hF : Isometry F)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {B : Set Space} (hB : MeasurableSet B) :
    volume ((fun p : ℝ × ℝ => F (ridgePairE (a*p.1,b*p.2))) ⁻¹' B) ≤
      (ENNReal.ofReal |b⁻¹| * ENNReal.ofReal |a⁻¹|) *
        Measure.euclideanHausdorffMeasure 2 B := by
  have hFB : MeasurableSet (F ⁻¹' B) := hF.continuous.measurable hB
  change volume ((fun p : ℝ × ℝ => (a*p.1,b*p.2)) ⁻¹' (ridgePairE ⁻¹' (F ⁻¹' B))) ≤ _
  rw [ridgePlane_rescale ha hb (ridgePairE_preserving.measurable hFB),
    ← Measure.map_apply ridgePairE_preserving.measurable hFB, ridgePairE_preserving.map_eq,
    ← ridgeIsometry_area F hF (F ⁻¹' B)]
  exact mul_le_mul_right (measure_mono (Set.image_preimage_subset F B)) _

def ridgeV (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]

def ridgeFrameS (a b : ℝ) (z : RidgeE2) : Space := ridgeV (a*z 0) (b*z 0) (z 1)

def ridgeFrameW (a b : ℝ) (z : RidgeE2) : Space := ridgeV (a*z 1) (z 0) (b*z 1)

def ridgeFrameXY (z : RidgeE2) : Space := ridgeV (z 0) (z 1) 0

lemma ridgeFrameS_isometry (a b : ℝ) (h : a^2+b^2=1) :
    Isometry (ridgeFrameS a b) := by
  apply Isometry.of_dist_eq
  intro z y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp [Fin.sum_univ_succ, ridgeFrameS, ridgeV, Real.dist_eq, sq_abs]
  linear_combination (z 0-y 0)^2 * h

lemma ridgeFrameW_isometry (a b : ℝ) (h : a^2+b^2=1) :
    Isometry (ridgeFrameW a b) := by
  apply Isometry.of_dist_eq
  intro z y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp [Fin.sum_univ_succ, ridgeFrameW, ridgeV, Real.dist_eq, sq_abs]
  linear_combination (z 1-y 1)^2 * h

lemma ridgeFrameXY_isometry : Isometry ridgeFrameXY := by
  apply Isometry.of_dist_eq
  intro z y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  simp [ridgeFrameXY, ridgeV, Fin.sum_univ_succ, Real.dist_eq, sq_abs]

lemma ridgeV_inner (x y z X Y Z : ℝ) :
    inner ℝ (ridgeV x y z) (ridgeV X Y Z) = x*X+y*Y+z*Z := by
  simp [ridgeV, PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
  ring

lemma ridgeProjection_axis (c : Cylinder) {y : Space}
    (hy : inner ℝ c.axis y = 0) (t : ℝ) :
    projection c.axis (y + t • c.axis) = y := by
  simp [projection, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    c.unit_axis, hy]

lemma ridgeBase_representative (c : Cylinder) {v y z : Space} {r : ℝ}
    (hr : r ≠ 0) (hu : c.axis = r • v)
    (hy : inner ℝ v y = 0) (hz : ∃ t : ℝ, z = y + t • v)
    (hc : z ∈ c.carrier) : y ∈ c.base := by
  have hy' : inner ℝ c.axis y = 0 := by rw [hu, real_inner_smul_left, hy, mul_zero]
  obtain ⟨t,ht⟩ := hz
  have ht' : z = y + (t/r) • c.axis := by
    rw [hu, smul_smul, div_mul_cancel₀ _ hr, ← ht]
  obtain ⟨b,hb,q,hq⟩ := hc
  have he : projection c.axis z = y := by rw [ht', ridgeProjection_axis c hy']
  have he' : projection c.axis z = b := by rw [hq, ridgeProjection_axis c (c.perpendicular b hb)]
  rwa [← he, he']
```
