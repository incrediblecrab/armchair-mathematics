```lean
open Set Filter MeasureTheory Real intervalIntegral

abbrev RidgeXYZ := ℝ × (ℝ × ℝ)
abbrev RidgePlane := ℝ × ℝ
abbrev RidgeE2 := EuclideanSpace ℝ (Fin 2)

def ridgeBand (x : ℝ) : Set ℝ :=
  {t | x ≤ 2 * |t| ∧ 2 * |t| ≤ 1 + x}

def ridgeRegion (x s w : ℝ) : Prop :=
  s ∈ ridgeBand x ∧ w ∈ ridgeBand (-x)

def ridgeSet : Set RidgeXYZ := {z | ridgeRegion z.1 z.2.1 z.2.2}

def ridgeTetra : Set RidgeXYZ :=
  {z | 2*|z.2.1| ≤ 1+z.1 ∧ 2*|z.2.2| ≤ 1-z.1}

lemma ridgeSet_subset : ridgeSet ⊆ ridgeTetra := by
  intro z hz
  exact ⟨hz.1.2, by simpa only [sub_eq_add_neg] using hz.2.2⟩

lemma ridgeSet_measurable : MeasurableSet ridgeSet := by
  change MeasurableSet
    (({z : RidgeXYZ | z.1 ≤ 2 * |z.2.1|} ∩ {z | 2 * |z.2.1| ≤ 1 + z.1}) ∩
     ({z | -z.1 ≤ 2 * |z.2.2|} ∩ {z | 2 * |z.2.2| ≤ 1 + -z.1}))
  repeat' apply MeasurableSet.inter
  all_goals apply measurableSet_le <;> fun_prop

lemma ridgeBand_volume_nonpos {x : ℝ} (hx : x ≤ 0) :
    volume (ridgeBand x) = ENNReal.ofReal (1 + x) := by
  have he : ridgeBand x = Icc (-((1+x)/2)) ((1+x)/2) := by
    ext t
    change (x ≤ 2 * |t| ∧ 2 * |t| ≤ 1+x) ↔
      -((1+x)/2) ≤ t ∧ t ≤ (1+x)/2
    rw [← abs_le]
    constructor
    · rintro ⟨_, h⟩
      linarith
    · intro h
      constructor <;> linarith [abs_nonneg t]
  rw [he, Real.volume_Icc]
  congr 1
  ring

lemma ridgeBand_volume_nonneg {x : ℝ} (hx : 0 ≤ x) :
    volume (ridgeBand x) = 1 := by
  rcases eq_or_lt_of_le hx with h | hp
  · subst x
    rw [ridgeBand_volume_nonpos le_rfl]
    norm_num
  let L := Icc (-((1+x)/2)) (-(x/2))
  let R := Icc (x/2) ((1+x)/2)
  have he : ridgeBand x = L ∪ R := by
    ext t
    change (x ≤ 2*|t| ∧ 2*|t| ≤ 1+x) ↔
      (-((1+x)/2) ≤ t ∧ t ≤ -(x/2)) ∨ (x/2 ≤ t ∧ t ≤ (1+x)/2)
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      constructor
      · rintro ⟨h₁,h₂⟩
        exact Or.inr ⟨by linarith, by linarith⟩
      · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) <;> constructor <;> linarith
    · rw [abs_of_nonpos ht]
      constructor
      · rintro ⟨h₁,h₂⟩
        exact Or.inl ⟨by linarith, by linarith⟩
      · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) <;> constructor <;> linarith
  have hd : Disjoint L R := by
    apply Set.disjoint_left.mpr
    intro t hL hR
    have hl : t ≤ -(x/2) := hL.2
    have hr : x/2 ≤ t := hR.1
    linarith
  rw [he, measure_union hd (show MeasurableSet R from measurableSet_Icc)]
  dsimp only [L, R]
  rw [Real.volume_Icc, Real.volume_Icc,
    show -(x/2) - -((1+x)/2) = 1/2 by ring,
    show (1+x)/2 - x/2 = 1/2 by ring,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma ridgeBand_volume_le_one (x : ℝ) : volume (ridgeBand x) ≤ 1 := by
  rcases le_total 0 x with hx | hx
  · exact (ridgeBand_volume_nonneg hx).le
  · rw [ridgeBand_volume_nonpos hx, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)

lemma ridgeRegion_edgeS (x w : ℝ) :
    volume {s : ℝ | ridgeRegion x s w} ≤ 1 := by
  apply le_trans _ (ridgeBand_volume_le_one x)
  exact measure_mono (fun _ hs => hs.1)

lemma ridgeRegion_edgeW (x s : ℝ) :
    volume {w : ℝ | ridgeRegion x s w} ≤ 1 := by
  apply le_trans _ (ridgeBand_volume_le_one (-x))
  exact measure_mono (fun _ hw => hw.2)

lemma ridgeRegion_tiltS (q k w : ℝ) :
    volume {x : ℝ | ridgeRegion x (q+k*x) w} ≤ 1 := by
  calc
    _ ≤ volume (Icc (-(2*|w|)) (1-2*|w|)) := by
      apply measure_mono
      intro x hx
      have hw := hx.2
      change -x ≤ 2 * |w| ∧ 2 * |w| ≤ 1 + -x at hw
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    _ = 1 := by
      rw [Real.volume_Icc, show 1-2*|w| - -(2*|w|) = 1 by ring,
        ENNReal.ofReal_one]

lemma ridgeRegion_tiltW (s q k : ℝ) :
    volume {x : ℝ | ridgeRegion x s (q+k*x)} ≤ 1 := by
  calc
    _ ≤ volume (Icc (2*|s|-1) (2*|s|)) := by
      apply measure_mono
      intro x hx
      obtain ⟨h₁,h₂⟩ : x ≤ 2*|s| ∧ 2*|s| ≤ 1+x := hx.1
      exact ⟨by linarith, h₁⟩
    _ = 1 := by
      rw [Real.volume_Icc, show 2*|s| - (2*|s|-1) = 1 by ring,
        ENNReal.ofReal_one]

lemma ridgeBand_product (x : ℝ) :
    volume (ridgeBand x) * volume (ridgeBand (-x)) = ENNReal.ofReal (1 - |x|) := by
  rcases le_total 0 x with hx | hx
  · rw [ridgeBand_volume_nonneg hx, ridgeBand_volume_nonpos (neg_nonpos.mpr hx),
      one_mul, abs_of_nonneg hx, sub_eq_add_neg]
  · rw [ridgeBand_volume_nonpos hx, ridgeBand_volume_nonneg (neg_nonneg.mpr hx),
      mul_one, abs_of_nonpos hx, sub_neg_eq_add]

lemma ridgeRegion_mass :
    (∫⁻ x : ℝ, volume (ridgeBand x) * volume (ridgeBand (-x))) = 1 := by
  simp_rw [ridgeBand_product]
  let f := fun x : ℝ => 1 - |x|
  change (∫⁻ x, ENNReal.ofReal (f x)) = 1
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hlen : (-1 : ℝ) ≤ 1 := by norm_num
  have hval : (∫ x in (-1 : ℝ)..1, f x) = 1 := by
    have hl : (∫ x in (-1 : ℝ)..0, f x) = ∫ x in (-1 : ℝ)..0, 1 + x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
      simp only [f, abs_of_nonpos hx.2, sub_neg_eq_add]
    have hr : (∫ x in (0 : ℝ)..1, f x) = ∫ x in (0 : ℝ)..1, 1 - x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      simp only [f, abs_of_nonneg hx.1]
    have hC (a b : ℝ) : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b :=
      continuous_const.intervalIntegrable a b
    have hI (a b : ℝ) : IntervalIntegrable (fun x : ℝ => x) volume a b :=
      continuous_id.intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-1) 0) (hf.intervalIntegrable 0 1), hl, hr,
      intervalIntegral.integral_add (hC (-1) 0) (hI (-1) 0),
      intervalIntegral.integral_sub (hC 0 1) (hI 0 1)]
    norm_num [intervalIntegral.integral_const, integral_id]
  have hpos : ∀ᵐ x ∂(volume.restrict (Ioc (-1:ℝ) 1)), 0 ≤ f x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := (-1:ℝ)) (b := 1))] with x hx
    exact sub_nonneg.mpr (abs_le.mpr ⟨hx.1.le, hx.2⟩)
  calc
    _ = ∫⁻ x in Ioc (-1:ℝ) 1, ENNReal.ofReal (f x) := by
      rw [← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ Ioc (-1:ℝ) 1
      · simp [hx]
      · have hz : f x ≤ 0 := by
          change 1 - |x| ≤ 0
          rcases le_or_gt x (-1) with h | h
          · rw [abs_of_nonpos (by linarith : x ≤ 0)]
            linarith
          · have h' : 1 < x := lt_of_not_ge (fun hh => hx ⟨h,hh⟩)
            rw [abs_of_nonneg (by linarith : 0 ≤ x)]
            linarith
        simp [hx, ENNReal.ofReal_eq_zero.mpr hz]
    _ = ENNReal.ofReal (∫ x in (-1:ℝ)..1, f x) := by
      rw [intervalIntegral.integral_of_le hlen]
      exact (ofReal_integral_eq_lintegral_ofReal ((hf.intervalIntegrable (-1) 1).1) hpos).symm
    _ = 1 := by rw [hval, ENNReal.ofReal_one]

lemma ridgeSet_volume : volume ridgeSet = 1 := by
  change ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))) ridgeSet = 1
  rw [Measure.prod_apply ridgeSet_measurable, ← ridgeRegion_mass]
  apply lintegral_congr
  intro x
  change ((volume : Measure ℝ).prod volume) ((ridgeBand x) ×ˢ (ridgeBand (-x))) = _
  rw [Measure.prod_prod]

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

def RidgeDir.chart : RidgeDir → RidgeXYZ → RidgeXYZ
  | .edgeS, (t,x,w) => (x,t,w)
  | .edgeW, (t,x,s) => (x,s,t)
  | .tiltS k, (t,q,w) => (t,q+k*t,w)
  | .tiltW k, (t,s,q) => (t,s,q+k*t)

lemma RidgeDir.quotient_measurable (d : RidgeDir) : Measurable d.quotient := by
  cases d with
  | edgeS => change Measurable (fun z : RidgeXYZ => (z.1,z.2.2)); fun_prop
  | edgeW => change Measurable (fun z : RidgeXYZ => (z.1,z.2.1)); fun_prop
  | tiltS k =>
    change Measurable (fun z : RidgeXYZ => (z.2.1-k*z.1,z.2.2))
    fun_prop
  | tiltW k =>
    change Measurable (fun z : RidgeXYZ => (z.2.1,z.2.2-k*z.1))
    fun_prop

lemma RidgeDir.quotient_chart (d : RidgeDir) (t : ℝ) (p : RidgePlane) :
    d.quotient (d.chart (t,p)) = p := by
  obtain ⟨a,b⟩ := p
  cases d <;> simp [RidgeDir.quotient,RidgeDir.chart]

private lemma ridgeSwap : MeasurePreserving (Prod.swap : RidgePlane → RidgePlane)
    volume volume := by
  refine ⟨measurable_swap, ?_⟩
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply measurable_swap hE]
  change ((volume : Measure ℝ).prod volume) (Prod.swap ⁻¹' E) =
    ((volume : Measure ℝ).prod volume) E
  rw [Measure.prod_apply_symm (measurable_swap hE), Measure.prod_apply hE]
  rfl

lemma ridgeChart_shear (g : ℝ → RidgePlane) (hg : Measurable g) :
    MeasurePreserving (fun z : RidgeXYZ => (z.1, z.2 + g z.1)) volume volume := by
  let L := fun z : RidgeXYZ => (z.1, z.2 + g z.1)
  have hL : Measurable L :=
    measurable_fst.prodMk (measurable_snd.add (hg.comp measurable_fst))
  refine ⟨hL, ?_⟩
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply hL hE]
  change ((volume : Measure ℝ).prod volume) (L ⁻¹' E) =
    ((volume : Measure ℝ).prod volume) E
  rw [Measure.prod_apply (hL hE), Measure.prod_apply hE]
  apply lintegral_congr
  intro t
  change volume ((fun p : RidgePlane => p + g t) ⁻¹' ((Prod.mk t) ⁻¹' E)) =
    volume ((Prod.mk t) ⁻¹' E)
  have hm : MeasurePreserving (fun p : RidgePlane => p + g t) volume volume :=
    measurePreserving_add_right volume (g t)
  have hEt : MeasurableSet ((Prod.mk t) ⁻¹' E) :=
    (measurable_const.prodMk measurable_id) hE
  rw [← Measure.map_apply hm.measurable hEt, hm.map_eq]

lemma RidgeDir.chart_preserving (d : RidgeDir) :
    MeasurePreserving d.chart volume volume := by
  have ha : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ RidgeXYZ) volume volume :=
    volume_preserving_prodAssoc
  have hi : MeasurePreserving (id : ℝ → ℝ) volume volume := MeasurePreserving.id _
  have hs : MeasurePreserving RidgeDir.edgeS.chart volume volume :=
    ha.comp ((ridgeSwap.prod hi).comp ha.symm)
  cases d with
  | edgeS => exact hs
  | edgeW => exact (hi.prod ridgeSwap).comp hs
  | tiltS k =>
    have h := ridgeChart_shear (fun t => (k*t,0)) (by fun_prop)
    convert h using 1
    funext ⟨t,a,b⟩
    change (t,a+k*t,b) = (t,a+k*t,b+0)
    rw [add_zero]
  | tiltW k =>
    have h := ridgeChart_shear (fun t => (0,k*t)) (by fun_prop)
    convert h using 1
    funext ⟨t,a,b⟩
    change (t,a,b+k*t) = (t,a+0,b+k*t)
    rw [add_zero]

lemma RidgeDir.fiber_volume (d : RidgeDir) (p : RidgePlane) :
    volume {t : ℝ | d.chart (t,p) ∈ ridgeSet} ≤ 1 := by
  obtain ⟨a,b⟩ := p
  cases d with
  | edgeS => exact ridgeRegion_edgeS a b
  | edgeW => exact ridgeRegion_edgeW a b
  | tiltS k => exact ridgeRegion_tiltS a k b
  | tiltW k => exact ridgeRegion_tiltW a b k

lemma ridge_marginal (d : RidgeDir) {E : Set RidgePlane} (hE : MeasurableSet E) :
    volume (ridgeSet ∩ d.quotient ⁻¹' E) ≤ volume E := by
  classical
  let C := ridgeSet ∩ d.quotient ⁻¹' E
  have hC : MeasurableSet C := ridgeSet_measurable.inter (d.quotient_measurable hE)
  have hL := d.chart_preserving
  calc
    volume (ridgeSet ∩ d.quotient ⁻¹' E) = volume (d.chart ⁻¹' C) := by
      change volume C = volume (d.chart ⁻¹' C)
      rw [← Measure.map_apply hL.measurable hC, hL.map_eq]
    _ = ∫⁻ p : RidgePlane, volume ((fun t : ℝ => (t,p)) ⁻¹' (d.chart ⁻¹' C)) := by
      exact Measure.prod_apply_symm (hL.measurable hC)
    _ ≤ ∫⁻ p : RidgePlane, E.indicator (fun _ => (1 : ENNReal)) p := by
      apply lintegral_mono
      intro p
      by_cases hp : p ∈ E
      · rw [Set.indicator_of_mem hp]
        refine le_trans (measure_mono ?_) (d.fiber_volume p)
        intro t ht
        exact ht.1
      · have he : ((fun t : ℝ => (t,p)) ⁻¹' (d.chart ⁻¹' C)) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro t ht
          apply hp
          rw [← d.quotient_chart t p]
          exact ht.2
        simp [he,hp]
    _ = volume E := by simp [lintegral_indicator hE]

theorem ridge_scaled_cover {m : ℕ} (d : Fin m → RidgeDir) (E : Fin m → Set RidgePlane)
    (hE : ∀ i, MeasurableSet (E i))
    (hcov : ∀ z ∈ ridgeTetra, ∃ i, (d i).quotient z ∈ E i) :
    (1 : ENNReal) ≤ ∑ i, volume (E i) := by
  calc
    1 = volume ridgeSet := ridgeSet_volume.symm
    _ ≤ volume (⋃ i, ridgeSet ∩ (d i).quotient ⁻¹' E i) := by
      apply measure_mono
      intro z hz
      obtain ⟨i,hi⟩ := hcov z (ridgeSet_subset hz)
      exact Set.mem_iUnion.mpr ⟨i,hz,hi⟩
    _ ≤ ∑' i, volume (ridgeSet ∩ (d i).quotient ⁻¹' E i) := measure_iUnion_le _
    _ = ∑ i, volume (ridgeSet ∩ (d i).quotient ⁻¹' E i) := tsum_fintype _
    _ ≤ _ := Finset.sum_le_sum (fun i _ => ridge_marginal (d i) (hE i))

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
    volume ((fun p : RidgePlane => F (ridgePairE (a*p.1,b*p.2))) ⁻¹' B) ≤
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

theorem ridge_weighted_cover {m : ℕ} (d : Fin m → RidgeDir) (c : Fin m → Cylinder)
    (haxis : ∀ i, ∃ r : ℝ, r ≠ 0 ∧ (c i).axis = r • (d i).vec)
    (hc : Covers ridgeBody c) :
    (1 : ℝ) ≤ ∑ i, (d i).cost * area (c i).base := by
  let E := fun i => (d i).lift ⁻¹' (c i).base
  have hm (i) : MeasurableSet (E i) := (d i).lift_measurable (c i).measurable
  have he := ridge_scaled_cover d E hm (by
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

def ridgeTriangle : Set RidgePlane :=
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

lemma ridgeBody_minShadow : minShadowArea ridgeBody ≤ 2*Real.sqrt 2 := by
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
  rw [ridgeIsometry_area ridgeFrameXY ridgeFrameXY_isometry,
    ← Measure.map_apply hp.measurable ridgeTriangle_measurable,
    hp.map_eq,ridgeTriangle_volume] at H
  change (Measure.euclideanHausdorffMeasure 2 _).toReal ≤ _
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ 2*Real.sqrt 2 by positivity)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top H

theorem ridge_tetrahedron_cover {m : ℕ} (d : Fin m → RidgeDir) (c : Fin m → Cylinder)
    (hd : ∀ i, (d i).admissible)
    (haxis : ∀ i, ∃ r : ℝ, r ≠ 0 ∧ (c i).axis = r • (d i).vec)
    (hc : Covers ridgeBody c) :
    minShadowArea ridgeBody / 2 ≤ totalArea c := by
  have h := ridge_physical_lower d c hd (ridge_weighted_cover d c haxis hc)
  linarith only [ridgeBody_minShadow, h]
```
