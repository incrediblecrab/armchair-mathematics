```lean
open Set Filter MeasureTheory Real intervalIntegral

def ridgeBand (x : ℝ) : Set ℝ :=
  {t | x ≤ 2 * |t| ∧ 2 * |t| ≤ 1 + x}

def ridgeRegion (x s w : ℝ) : Prop :=
  s ∈ ridgeBand x ∧ w ∈ ridgeBand (-x)

def ridgeSet : Set (ℝ × (ℝ × ℝ)) :=
  {z | ridgeRegion z.1 z.2.1 z.2.2}

lemma ridgeBand_measurable (x : ℝ) : MeasurableSet (ridgeBand x) := by
  change MeasurableSet ({t : ℝ | x ≤ 2 * |t|} ∩ {t : ℝ | 2 * |t| ≤ 1 + x})
  apply MeasurableSet.inter <;> apply measurableSet_le <;> fun_prop

lemma ridgeSet_measurable : MeasurableSet ridgeSet := by
  change MeasurableSet
    (({z : ℝ × (ℝ × ℝ) | z.1 ≤ 2 * |z.2.1|} ∩ {z | 2 * |z.2.1| ≤ 1 + z.1}) ∩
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
```
