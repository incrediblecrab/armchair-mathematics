```lean
open scoped ENNReal

def shadowSlabLine (p : ℝ × ℝ) (x : ℝ) : ℝ := p.1 * x + p.2

private theorem shadowSlabLine_le {a b x : ℝ} (hx : x ∈ Icc a b)
    {p q : ℝ × ℝ} (ha : shadowSlabLine p a ≤ shadowSlabLine q a)
    (hb : shadowSlabLine p b ≤ shadowSlabLine q b) :
    shadowSlabLine p x ≤ shadowSlabLine q x := by
  unfold shadowSlabLine at *
  rcases le_total p.1 q.1 with h | h
  · nlinarith only [ha, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx.1)]
  · nlinarith only [hb, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx.2)]

private theorem shadowSlabLine_integral (p : ℝ × ℝ) (a b : ℝ) :
    (∫ x : ℝ in a..b, shadowSlabLine p x) =
      (b-a) * shadowSlabLine p ((a+b)/2) := by
  have hid : (∫ x : ℝ in a..b, x) = (b^2-a^2)/2 := by
    calc
      _ = ∫ x : ℝ in a..b, x^1 := by simp
      _ = _ := by rw [integral_pow]; norm_num
  have hm : Continuous (fun x : ℝ => p.1 * x) := by fun_prop
  have hc : Continuous (fun _ : ℝ => p.2) := continuous_const
  unfold shadowSlabLine
  rw [intervalIntegral.integral_add (hm.intervalIntegrable a b) (hc.intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hid]
  simp only [smul_eq_mul]
  ring

def shadowSlabBand (a b : ℝ) (p q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc a b ∧ z.2 ∈ Icc (shadowSlabLine p z.1) (shadowSlabLine q z.1)}

theorem shadowSlab_union_midpoint_price
    {m : ℕ} (a b : ℝ) (hab : a ≤ b) (p q : Fin m → ℝ × ℝ)
    (hband : ∀ i, shadowSlabLine (p i) a ≤ shadowSlabLine (q i) a ∧
      shadowSlabLine (p i) b ≤ shadowSlabLine (q i) b)
    (horder : ∀ i j, i < j →
      shadowSlabLine (q i) a ≤ shadowSlabLine (p j) a ∧
      shadowSlabLine (q i) b ≤ shadowSlabLine (p j) b) :
    ((volume : Measure ℝ).prod volume) (⋃ i, shadowSlabBand a b (p i) (q i)) =
      ∑ i, ENNReal.ofReal ((b-a) *
        (shadowSlabLine (q i) ((a+b)/2) - shadowSlabLine (p i) ((a+b)/2))) := by
  classical
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let C (i : Fin m) := shadowSlabBand a b (p i) (q i)
  let H (i : Fin m) : Set (ℝ × ℝ) :=
    {z | z.1 ∈ Icc a b ∧ z.2 ∈ Ioc (shadowSlabLine (p i) z.1) (shadowSlabLine (q i) z.1)}
  let price (i : Fin m) := ENNReal.ofReal ((b-a) *
    (shadowSlabLine (q i) ((a+b)/2) - shadowSlabLine (p i) ((a+b)/2)))
  have ml (v : ℝ × ℝ) : Measurable (fun z : ℝ × ℝ => shadowSlabLine v z.1) := by
    unfold shadowSlabLine
    fun_prop
  have mC (i : Fin m) : MeasurableSet (C i) :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_le (ml (p i)) measurable_snd).inter
        (measurableSet_le measurable_snd (ml (q i))))
  have mH (i : Fin m) : MeasurableSet (H i) :=
    (measurableSet_Icc.preimage measurable_fst).inter
      ((measurableSet_lt (ml (p i)) measurable_snd).inter
        (measurableSet_le measurable_snd (ml (q i))))
  have fiber (F : ℝ → Set ℝ) (x : ℝ) :
      Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 ∈ Icc a b ∧ z.2 ∈ F z.1} =
        if x ∈ Icc a b then F x else ∅ := by
    ext y
    change (x ∈ Icc a b ∧ y ∈ F x) ↔ y ∈ (if x ∈ Icc a b then F x else ∅)
    by_cases hx : x ∈ Icc a b
    · rw [if_pos hx]
      exact and_iff_right hx
    · rw [if_neg hx]
      exact ⟨fun h => hx h.1, False.elim⟩
  have fC (i : Fin m) (x : ℝ) : Prod.mk x ⁻¹' C i =
      if x ∈ Icc a b then Icc (shadowSlabLine (p i) x) (shadowSlabLine (q i) x) else ∅ :=
    fiber (fun t => Icc (shadowSlabLine (p i) t) (shadowSlabLine (q i) t)) x
  have fH (i : Fin m) (x : ℝ) : Prod.mk x ⁻¹' H i =
      if x ∈ Icc a b then Ioc (shadowSlabLine (p i) x) (shadowSlabLine (q i) x) else ∅ :=
    fiber (fun t => Ioc (shadowSlabLine (p i) t) (shadowSlabLine (q i) t)) x
  have oneC (i : Fin m) : μ (C i) = price i := by
    let d (x : ℝ) := shadowSlabLine (q i) x - shadowSlabLine (p i) x
    have co (v : ℝ × ℝ) : Continuous (shadowSlabLine v) := by
      unfold shadowSlabLine
      fun_prop
    have hi : IntegrableOn d (Icc a b) volume :=
      ((co (q i)).sub (co (p i))).continuousOn.integrableOn_Icc
    have hn : 0 ≤ᵐ[volume.restrict (Icc a b)] d := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (show MeasurableSet (Icc a b) from measurableSet_Icc)] with x hx
      exact sub_nonneg.mpr (shadowSlabLine_le hx (hband i).1 (hband i).2)
    change ((volume : Measure ℝ).prod volume) (C i) = _
    rw [Measure.prod_apply (mC i)]
    calc
      _ = ∫⁻ x : ℝ, (Icc a b).indicator (fun t => ENNReal.ofReal (d t)) x := by
        apply lintegral_congr
        intro x
        rw [fC]
        by_cases hx : x ∈ Icc a b
        · simp only [if_pos hx, indicator_of_mem hx, Real.volume_Icc, d]
        · simp only [if_neg hx, indicator_of_notMem hx, measure_empty]
      _ = ENNReal.ofReal (∫ x in Icc a b, d x) := by
        rw [lintegral_indicator measurableSet_Icc, ofReal_integral_eq_lintegral_ofReal hi hn]
      _ = price i := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
        dsimp only [d, price]
        rw [intervalIntegral.integral_sub ((co (q i)).intervalIntegrable _ _)
          ((co (p i)).intervalIntegrable _ _), shadowSlabLine_integral, shadowSlabLine_integral,
          mul_sub]
  have oneH (i : Fin m) : μ (H i) = price i := by
    rw [← oneC i]
    change ((volume : Measure ℝ).prod volume) (H i) =
      ((volume : Measure ℝ).prod volume) (C i)
    rw [Measure.prod_apply (mH i), Measure.prod_apply (mC i)]
    apply lintegral_congr
    intro x
    rw [fC, fH]
    by_cases hx : x ∈ Icc a b <;> simp [hx, Real.volume_Icc, Real.volume_Ioc]
  have hdlt (i j : Fin m) (hij : i < j) : Disjoint (H i) (H j) := by
    apply Set.disjoint_left.mpr
    intro z hi hj
    have hi' : z.1 ∈ Icc a b ∧
        z.2 ∈ Ioc (shadowSlabLine (p i) z.1) (shadowSlabLine (q i) z.1) := hi
    have hj' : z.1 ∈ Icc a b ∧
        z.2 ∈ Ioc (shadowSlabLine (p j) z.1) (shadowSlabLine (q j) z.1) := hj
    exact (not_lt_of_ge (hi'.2.2.trans
      (shadowSlabLine_le hi'.1 (horder i j hij).1 (horder i j hij).2))) hj'.2.1
  have hd : Pairwise (fun i j => Disjoint (H i) (H j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hdlt i j h
    · exact (hdlt j i h).symm
  change μ (⋃ i, C i) = ∑ i, price i
  apply le_antisymm
  · simpa only [tsum_fintype, oneC] using (measure_iUnion_le (μ := μ) C)
  · calc
      (∑ i, price i) = μ (⋃ i, H i) := by
        rw [measure_iUnion hd mH, tsum_fintype]
        simp only [oneH]
      _ ≤ μ (⋃ i, C i) := by
        apply measure_mono
        apply iUnion_mono
        intro i z hz
        exact ⟨hz.1, hz.2.1.le, hz.2.2⟩
```
