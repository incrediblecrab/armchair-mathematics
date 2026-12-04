```lean
open Set Filter MeasureTheory Real intervalIntegral

abbrev RidgeXYZ := ℝ × (ℝ × ℝ)
abbrev RidgePlane := ℝ × ℝ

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
```
