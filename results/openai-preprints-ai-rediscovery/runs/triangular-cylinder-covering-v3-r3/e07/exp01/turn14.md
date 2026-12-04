```lean
open Set MeasureTheory

abbrev RidgeXYZ := ℝ × (ℝ × ℝ)
abbrev RidgePlane := ℝ × ℝ
abbrev RidgeE2 := EuclideanSpace ℝ (Fin 2)

def ridgeTetra : Set RidgeXYZ :=
  {z | 2*|z.2.1| ≤ 1+z.1 ∧ 2*|z.2.2| ≤ 1-z.1}

inductive RidgeDir where
  | edgeS
  | edgeW
  | tiltS (k : ℝ)
  | tiltW (k : ℝ)

def RidgeDir.quotient : RidgeDir → RidgeXYZ → RidgePlane
  | .edgeS, (x,_,w) => (x,w)
  | .edgeW, (x,s,_) => (x,s)
  | .tiltS k, (x,s,w) => (s-k*x,w)
  | .tiltW k, (x,s,w) => (s,w-k*x)

def ridgePairE (p : RidgePlane) : RidgeE2 :=
  WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)

lemma ridgePairE_preserving :
    MeasurePreserving ridgePairE volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

lemma ridgePlane_rescale {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    {E : Set RidgePlane} (hE : MeasurableSet E) :
    volume ((fun p : RidgePlane => (a*p.1,b*p.2)) ⁻¹' E) =
      (ENNReal.ofReal |b⁻¹| * ENNReal.ofReal |a⁻¹|) * volume E := by
  let f := fun t : ℝ => volume ((Prod.mk t) ⁻¹' E)
  have hf : Measurable f := measurable_measure_prodMk_left hE
  have hm : Measurable (fun p : RidgePlane => (a*p.1,b*p.2)) := by fun_prop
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
    volume ((fun p : RidgePlane => F (ridgePairE (a*p.1,b*p.2))) ⁻¹' B) ≤
      (ENNReal.ofReal |b⁻¹| * ENNReal.ofReal |a⁻¹|) *
        Measure.euclideanHausdorffMeasure 2 B := by
  have hFB : MeasurableSet (F ⁻¹' B) := hF.continuous.measurable hB
  change volume ((fun p : RidgePlane => (a*p.1,b*p.2)) ⁻¹' (ridgePairE ⁻¹' (F ⁻¹' B))) ≤ _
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
  simp [projection, inner_add_right, real_inner_smul_right, c.unit_axis, hy]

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

noncomputable def ridgeSlope (k : ℝ) := Real.sqrt 2 * k
noncomputable def ridgeUnit (k : ℝ) := (Real.sqrt (1+(ridgeSlope k)^2))⁻¹

lemma ridgeUnit_pos (k : ℝ) : 0 < ridgeUnit k := by unfold ridgeUnit; positivity

lemma ridgeUnit_sq (k : ℝ) : (1+(ridgeSlope k)^2)*(ridgeUnit k)^2 = 1 := by
  unfold ridgeUnit
  rw [inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]

noncomputable def RidgeDir.vec : RidgeDir → Space
  | .edgeS => ridgeV 0 1 0
  | .edgeW => ridgeV 0 0 1
  | .tiltS k => ridgeV 1 (ridgeSlope k) 0
  | .tiltW k => ridgeV 1 0 (ridgeSlope k)

noncomputable def RidgeDir.frame : RidgeDir → RidgeE2 → Space
  | .edgeS => ridgeFrameS 1 0
  | .edgeW => ridgeFrameXY
  | .tiltS k => ridgeFrameS (-(ridgeSlope k)*ridgeUnit k) (ridgeUnit k)
  | .tiltW k => ridgeFrameW (-(ridgeSlope k)*ridgeUnit k) (ridgeUnit k)

noncomputable def RidgeDir.scales : RidgeDir → ℝ × ℝ
  | .edgeS | .edgeW => (1, Real.sqrt 2)
  | .tiltS k => (Real.sqrt 2 * ridgeUnit k, Real.sqrt 2)
  | .tiltW k => (Real.sqrt 2, Real.sqrt 2 * ridgeUnit k)

noncomputable def RidgeDir.lift (d : RidgeDir) (p : RidgePlane) : Space :=
  d.frame (ridgePairE (d.scales.1*p.1,d.scales.2*p.2))

noncomputable def ridgePhysical (z : RidgeXYZ) : Space :=
  ridgeV z.1 (Real.sqrt 2*z.2.1) (Real.sqrt 2*z.2.2)

noncomputable def ridgeBody : Set Space := ridgePhysical '' ridgeTetra

lemma RidgeDir.lift_perp (d : RidgeDir) (p : RidgePlane) :
    inner ℝ d.vec (d.lift p) = 0 := by
  cases d <;> simp only [RidgeDir.lift, RidgeDir.vec, RidgeDir.frame,
    ridgeFrameS, ridgeFrameW, ridgeFrameXY, ridgeV_inner] <;> ring

private lemma ridgeV_add_smul (x y z a b c t : ℝ) :
    ridgeV x y z + t • ridgeV a b c = ridgeV (x+t*a) (y+t*b) (z+t*c) := by
  ext i
  fin_cases i <;> rfl

private lemma ridgeMixedFiber (k x s : ℝ) :
    let d := ridgeSlope k
    let u := ridgeUnit k
    let q := Real.sqrt 2 * u * (s-k*x)
    u*q + (x-(-d*u*q))*d = Real.sqrt 2*s := by
  dsimp only
  have H := ridgeUnit_sq k
  unfold ridgeSlope at H ⊢
  linear_combination Real.sqrt 2*(s-k*x)*H

lemma RidgeDir.fiber (d : RidgeDir) (z : RidgeXYZ) :
    ∃ t : ℝ, ridgePhysical z = d.lift (d.quotient z) + t • d.vec := by
  obtain ⟨x,s,w⟩ := z
  cases d with
  | edgeS =>
    refine ⟨Real.sqrt 2*s, ?_⟩
    change ridgeV x (Real.sqrt 2*s) (Real.sqrt 2*w) =
      ridgeV (1*(1*x)) (0*(1*x)) (Real.sqrt 2*w) + _ • ridgeV 0 1 0
    rw [ridgeV_add_smul]
    simp
  | edgeW =>
    refine ⟨Real.sqrt 2*w, ?_⟩
    change ridgeV x (Real.sqrt 2*s) (Real.sqrt 2*w) =
      ridgeV (1*x) (Real.sqrt 2*s) 0 + _ • ridgeV 0 0 1
    rw [ridgeV_add_smul]
    simp
  | tiltS k =>
    let q := Real.sqrt 2 * ridgeUnit k * (s-k*x)
    let a := -(ridgeSlope k)*ridgeUnit k*q
    refine ⟨x-a, ?_⟩
    change ridgeV x (Real.sqrt 2*s) (Real.sqrt 2*w) =
      ridgeV a (ridgeUnit k*q) (Real.sqrt 2*w) + (x-a) • ridgeV 1 (ridgeSlope k) 0
    rw [ridgeV_add_smul, ridgeMixedFiber k x s]
    simp
  | tiltW k =>
    let q := Real.sqrt 2 * ridgeUnit k * (w-k*x)
    let a := -(ridgeSlope k)*ridgeUnit k*q
    refine ⟨x-a, ?_⟩
    change ridgeV x (Real.sqrt 2*s) (Real.sqrt 2*w) =
      ridgeV a (Real.sqrt 2*s) (ridgeUnit k*q) + (x-a) • ridgeV 1 0 (ridgeSlope k)
    rw [ridgeV_add_smul, ridgeMixedFiber k x w]
    simp

lemma RidgeDir.frame_isometry (d : RidgeDir) : Isometry d.frame := by
  have H (k : ℝ) : (-(ridgeSlope k)*ridgeUnit k)^2 + (ridgeUnit k)^2 = 1 := by
    linear_combination ridgeUnit_sq k
  cases d with
  | edgeS => exact ridgeFrameS_isometry 1 0 (by norm_num)
  | edgeW => exact ridgeFrameXY_isometry
  | tiltS k => exact ridgeFrameS_isometry _ _ (H k)
  | tiltW k => exact ridgeFrameW_isometry _ _ (H k)

lemma RidgeDir.lift_measurable (d : RidgeDir) : Measurable d.lift :=
  d.frame_isometry.continuous.measurable.comp (ridgePairE_preserving.measurable.comp
    (by fun_prop : Measurable (fun p : RidgePlane => (d.scales.1*p.1,d.scales.2*p.2))))

lemma RidgeDir.scales_pos (d : RidgeDir) : 0 < d.scales.1 ∧ 0 < d.scales.2 := by
  cases d <;> simp only [RidgeDir.scales] <;> constructor <;>
    first | exact mul_pos (by positivity) (ridgeUnit_pos _) | positivity

noncomputable def RidgeDir.cost : RidgeDir → ℝ
  | .edgeS | .edgeW => (Real.sqrt 2)⁻¹
  | .tiltS k | .tiltW k => Real.sqrt (1+2*k^2)/2

lemma ridgeScaledCost (k : ℝ) :
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * ridgeUnit k)⁻¹ = Real.sqrt (1+2*k^2)/2 := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he : (ridgeSlope k)^2 = 2*k^2 := by
    rw [ridgeSlope, mul_pow, h2]
  rw [ridgeUnit, he, mul_inv_rev, inv_inv]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  nlinarith only [h2]

lemma RidgeDir.scale_cost (d : RidgeDir) :
    |d.scales.2⁻¹| * |d.scales.1⁻¹| = d.cost := by
  rw [abs_of_pos (inv_pos.mpr d.scales_pos.2), abs_of_pos (inv_pos.mpr d.scales_pos.1)]
  cases d with
  | edgeS | edgeW => simp [RidgeDir.scales,RidgeDir.cost]
  | tiltS k => exact ridgeScaledCost k
  | tiltW k => simpa only [RidgeDir.scales,RidgeDir.cost,mul_comm] using ridgeScaledCost k

def RidgeDir.admissible : RidgeDir → Prop
  | .edgeS | .edgeW => True
  | .tiltS k | .tiltW k => k^2 ≤ 1/2

lemma RidgeDir.cost_bound (d : RidgeDir) (h : d.admissible) :
    d.cost ≤ (Real.sqrt 2)⁻¹ := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have he : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  cases d with
  | edgeS | edgeW => exact le_rfl
  | tiltS k | tiltW k =>
    change k^2 ≤ 1/2 at h
    change Real.sqrt (1+2*k^2)/2 ≤ _
    rw [he]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by norm_num)

lemma RidgeDir.physical_cost (d : RidgeDir) (c : Cylinder) :
    volume (d.lift ⁻¹' c.base) ≤ ENNReal.ofReal d.cost *
      Measure.euclideanHausdorffMeasure 2 c.base := by
  have H := ridgeFrame_base_cost d.frame_isometry d.scales_pos.1.ne' d.scales_pos.2.ne'
    c.measurable
  rw [← ENNReal.ofReal_mul (abs_nonneg _), d.scale_cost] at H
  exact H

theorem ridge_weighted_cover_of_scaled
    (hscaled : ∀ {m : ℕ} (d : Fin m → RidgeDir) (E : Fin m → Set RidgePlane),
      (∀ i, MeasurableSet (E i)) → (∀ z ∈ ridgeTetra, ∃ i, (d i).quotient z ∈ E i) →
      (1 : ENNReal) ≤ ∑ i, volume (E i))
    {m : ℕ} (d : Fin m → RidgeDir) (c : Fin m → Cylinder)
    (haxis : ∀ i, ∃ r : ℝ, r ≠ 0 ∧ (c i).axis = r • (d i).vec)
    (hc : Covers ridgeBody c) :
    (1 : ℝ) ≤ ∑ i, (d i).cost * area (c i).base := by
  let E := fun i => (d i).lift ⁻¹' (c i).base
  have hm (i) : MeasurableSet (E i) := (d i).lift_measurable (c i).measurable
  have he := hscaled d E hm (by
    intro z hz
    obtain ⟨i,hi⟩ := hc (ridgePhysical z) ⟨z,hz,rfl⟩
    obtain ⟨r,hr,hu⟩ := haxis i
    exact ⟨i,ridgeBase_representative (c i) hr hu ((d i).lift_perp _) ((d i).fiber z) hi⟩)
  have H := he.trans (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (d i).physical_cost (c i)))
  have hne (i : Fin m) : ENNReal.ofReal (d i).cost *
      Measure.euclideanHausdorffMeasure 2 (c i).base ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (c i).finite_area
  have HH := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i _ => hne i)) H
  have hpos (i : Fin m) : 0 ≤ (d i).cost := by
    rw [← (d i).scale_cost]
    positivity
  simpa only [ENNReal.toReal_one, ENNReal.toReal_sum (fun i _ => hne i),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpos _), area] using HH

lemma ridge_physical_lower {m : ℕ} (d : Fin m → RidgeDir) (c : Fin m → Cylinder)
    (hd : ∀ i, (d i).admissible)
    (hw : (1 : ℝ) ≤ ∑ i, (d i).cost * area (c i).base) :
    Real.sqrt 2 ≤ totalArea c := by
  have H : (1 : ℝ) ≤ (Real.sqrt 2)⁻¹ * totalArea c := by
    apply hw.trans
    unfold totalArea
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right ((d i).cost_bound (hd i)) ENNReal.toReal_nonneg)
  rw [← div_eq_inv_mul] at H
  simpa only [one_mul] using (le_div_iff₀ (show 0 < Real.sqrt 2 by positivity)).mp H
```
