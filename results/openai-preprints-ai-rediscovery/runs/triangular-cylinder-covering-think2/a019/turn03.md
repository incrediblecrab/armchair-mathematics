```lean
open scoped ENNReal

namespace RailCollision

private theorem translate (f : ℝ → ℝ≥0∞) (hf : Measurable f) (v : ℝ) :
    (∫⁻ x : ℝ, f (x + v)) = ∫⁻ y : ℝ, f y := by
  have h : MeasurePreserving (fun x : ℝ => x + v) volume volume := by
    first | exact measurePreserving_add_right volume v | exact?
  first
  | exact h.lintegral_comp hf
  | exact h.lintegral_comp hf.aemeasurable
  | exact h.lintegral_comp_emb (Homeomorph.addRight v).measurableEmbedding

private theorem dilate (f : ℝ → ℝ≥0∞) (hf : Measurable f) (v : ℝ) (hv : v ≠ 0) :
    (∫⁻ x : ℝ, f (v * x)) = ENNReal.ofReal |v⁻¹| * ∫⁻ y : ℝ, f y := by
  have h : Measure.map (fun x : ℝ => v * x) volume =
      ENNReal.ofReal |v⁻¹| • (volume : Measure ℝ) := by
    first
    | exact Real.map_volume_mul_left hv
    | simpa [abs_inv] using Real.map_volume_mul_left hv
    | exact?
  have hm : Measurable (fun x : ℝ => v * x) := by fun_prop
  rw [← lintegral_map hf.aemeasurable hm.aemeasurable, h, lintegral_smul_measure]
  rfl

/-- Two distinct slopes make the shared-row collision integral factor exactly.
Here `a` and `b` can be the vertical section lengths of arbitrary Borel footprints;
the other component of either tilt only translates that vertical section. -/
theorem transverse_row_product (a b : ℝ → ℝ≥0∞) (ha : Measurable a)
    (hb : Measurable b) {p q : ℝ} (hpq : p ≠ q) :
    (∫⁻ t : ℝ, ∫⁻ s : ℝ, a (s-p*t) * b (s-q*t)) =
      (∫⁻ y : ℝ, a y) * (ENNReal.ofReal |(p-q)⁻¹| * ∫⁻ y : ℝ, b y) := by
  have shear (t : ℝ) :
      (∫⁻ s : ℝ, a (s-p*t) * b (s-q*t)) =
        ∫⁻ y : ℝ, a y * b (y+(p-q)*t) := by
    have he (s : ℝ) : s-p*t + (p-q)*t = s-q*t := by ring
    simpa only [← sub_eq_add_neg, he] using
      translate (fun y => a y * b (y+(p-q)*t))
        (ha.mul (hb.comp (by fun_prop))) (-(p*t))
  have travel (y : ℝ) :
      (∫⁻ t : ℝ, b (y+(p-q)*t)) = ENNReal.ofReal |(p-q)⁻¹| * ∫⁻ w : ℝ, b w := by
    have hm : Measurable (fun w : ℝ => b (w+y)) := hb.comp (by fun_prop)
    calc
      _ = ∫⁻ t : ℝ, b ((p-q)*t+y) := by simp only [add_comm y]
      _ = ENNReal.ofReal |(p-q)⁻¹| * ∫⁻ w : ℝ, b (w+y) :=
        dilate _ hm _ (sub_ne_zero.mpr hpq)
      _ = _ := by rw [translate b hb]
  have hm : Measurable (fun z : ℝ × ℝ => a z.2 * b (z.2+(p-q)*z.1)) :=
    (ha.comp measurable_snd).mul (hb.comp (by fun_prop))
  simp_rw [shear]
  calc
    _ = ∫⁻ y : ℝ, ∫⁻ t : ℝ, a y * b (y+(p-q)*t) :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ y : ℝ, a y * (ENNReal.ofReal |(p-q)⁻¹| * ∫⁻ w : ℝ, b w) := by
      apply lintegral_congr_ae
      filter_upwards with y
      have h : Measurable (fun t : ℝ => b (y+(p-q)*t)) := hb.comp (by fun_prop)
      rw [lintegral_const_mul _ h, travel]
    _ = _ := by
      first
      | exact lintegral_mul_const _ ha
      | rw [lintegral_mul_const _ ha]
      | rw [lintegral_mul_const _ ha.aemeasurable]
      | exact?

/-- A quantitative mixed-repair estimate on tetrahedral rectangle slices of
side lengths `t` and `1-t`. Sample two corners with a shared uniform row and
independent uniform columns. `f` and `g` bound their conditional repair
probabilities; `a` and `b` are the untruncated footprint section lengths.

In particular, for fixed distinct slopes and footprint areas both at most ε,
choosing η of order ε^(2/3) makes the mixed collision cost O(ε^(4/3)).
There is no bound on footprint diameters or on their number of components. -/
theorem tetrahedral_mixed_collision
    (a b : ℝ → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b)
    {p q η : ℝ} (hpq : p ≠ q) (hη : 0 < η) (hη' : η ≤ 1)
    (f g : ℝ → ℝ → ℝ≥0∞)
    (hf : ∀ t ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioc (0:ℝ) t,
      f t s ≤ 1 ∧ ENNReal.ofReal (1-t) * f t s ≤ a (s-p*t))
    (hg : ∀ t ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioc (0:ℝ) t,
      g t s ≤ 1 ∧ ENNReal.ofReal (1-t) * g t s ≤ b (s-q*t)) :
    (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ s in Ioc (0:ℝ) t,
      ENNReal.ofReal (min t (1-t)/t) * (f t s * g t s)) ≤
      ENNReal.ofReal (2/η) *
        ((∫⁻ y : ℝ, a y) * (ENNReal.ofReal |(p-q)⁻¹| * ∫⁻ y : ℝ, b y)) +
      ENNReal.ofReal η * ENNReal.ofReal η := by
  let C := ENNReal.ofReal (2/η)
  let J (t : ℝ) := ∫⁻ s : ℝ, a (s-p*t) * b (s-q*t)
  let tail := Ioc (1-η) (1:ℝ)
  let T := tail.indicator (fun _ : ℝ => ENNReal.ofReal η)
  have htM : MeasurableSet tail := measurableSet_Ioc
  have hTM : Measurable T := measurable_const.indicator htM
  have hjM : Measurable J := by
    have h : Measurable (fun z : ℝ × ℝ => a (z.2-p*z.1) * b (z.2-q*z.1)) :=
      (ha.comp (by fun_prop)).mul (hb.comp (by fun_prop))
    exact h.lintegral_prod_right'
  have price (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      (∫⁻ s in Ioc (0:ℝ) t, ENNReal.ofReal (min t (1-t)/t) * (f t s * g t s)) ≤
        C * J t + T t := by
    have ht0 : 0 < t := ht.1
    have hw : 0 ≤ 1-t := sub_nonneg.mpr ht.2
    by_cases h : η ≤ 1-t
    · have hsmall : min t (1-t)/t ≤ 2*(1-t) := by
        apply (div_le_iff₀ ht0).2
        by_cases ht' : t ≤ 1/2
        · apply (min_le_left _ _).trans
          nlinarith only [mul_nonneg ht0.le (show 0 ≤ 1-2*t by linarith)]
        · apply (min_le_right _ _).trans
          nlinarith only [mul_nonneg hw (show 0 ≤ 2*t-1 by linarith)]
      have hcoeff : min t (1-t)/t ≤ (2/η)*((1-t)*(1-t)) := by
        apply hsmall.trans
        rw [div_mul_eq_mul_div, le_div_iff₀ hη]
        nlinarith only [mul_nonneg hw (sub_nonneg.mpr h)]
      have hcost := ENNReal.ofReal_le_ofReal hcoeff
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2/η), ENNReal.ofReal_mul hw] at hcost
      have localBound (s : ℝ) (hs : s ∈ Ioc (0:ℝ) t) :
          ENNReal.ofReal (min t (1-t)/t) * (f t s * g t s) ≤
            C * (a (s-p*t) * b (s-q*t)) := by
        calc
          _ ≤ (C * (ENNReal.ofReal (1-t) * ENNReal.ofReal (1-t))) * (f t s * g t s) := by
            exact mul_le_mul_of_nonneg_right hcost zero_le
          _ = C * ((ENNReal.ofReal (1-t) * f t s) * (ENNReal.ofReal (1-t) * g t s)) := by ac_rfl
          _ ≤ _ := by gcongr <;> first | exact (hf t ht s hs).2 | exact (hg t ht s hs).2
      have hM : Measurable (fun s : ℝ => a (s-p*t) * b (s-q*t)) :=
        (ha.comp (by fun_prop)).mul (hb.comp (by fun_prop))
      calc
        _ ≤ ∫⁻ s in Ioc (0:ℝ) t, C * (a (s-p*t) * b (s-q*t)) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
          exact localBound s hs
        _ ≤ ∫⁻ s : ℝ, C * (a (s-p*t) * b (s-q*t)) := by
          first | exact lintegral_mono_measure Measure.restrict_le_self
                | exact lintegral_mono' Measure.restrict_le_self le_rfl
                | exact setLIntegral_le_lintegral _ _
        _ = C * J t := lintegral_const_mul _ hM
        _ ≤ _ := le_self_add
    · have hmem : t ∈ tail := ⟨by linarith, ht.2⟩
      have hfg (s : ℝ) (hs : s ∈ Ioc (0:ℝ) t) : f t s * g t s ≤ 1 := by
        calc
          _ ≤ (1 : ℝ≥0∞) * 1 := by gcongr <;> first | exact (hf t ht s hs).1 | exact (hg t ht s hs).1
          _ = _ := one_mul _
      have hnon : 0 ≤ min t (1-t)/t := div_nonneg (le_min ht0.le hw) ht0.le
      calc
        _ ≤ ∫⁻ _s in Ioc (0:ℝ) t, ENNReal.ofReal (min t (1-t)/t) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
          simpa using mul_le_mul_of_nonneg_left (hfg s hs)
            (zero_le : 0 ≤ ENNReal.ofReal (min t (1-t)/t))
        _ = ENNReal.ofReal (min t (1-t)/t) * ENNReal.ofReal t := by simp [Real.volume_Ioc]
        _ = ENNReal.ofReal (min t (1-t)) := by
          rw [← ENNReal.ofReal_mul hnon, div_mul_cancel₀ _ ht0.ne']
        _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (le_of_not_ge h))
        _ = T t := (Set.indicator_of_mem hmem _).symm
        _ ≤ _ := le_add_self
  have htail : (∫⁻ t : ℝ, T t) = ENNReal.ofReal η * ENNReal.ofReal η := by
    simp [T, lintegral_indicator, htM, tail, Real.volume_Ioc]
  calc
    _ ≤ ∫⁻ t in Ioc (0:ℝ) 1, C * J t + T t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
      exact price t ht
    _ ≤ ∫⁻ t : ℝ, C * J t + T t := by
      first | exact lintegral_mono_measure Measure.restrict_le_self
            | exact lintegral_mono' Measure.restrict_le_self le_rfl
            | exact setLIntegral_le_lintegral _ _
    _ = _ := by
      rw [lintegral_add_right _ hTM, lintegral_const_mul _ hjM, htail]
      exact congrArg (fun z => C*z + ENNReal.ofReal η * ENNReal.ofReal η)
        (transverse_row_product a b ha hb hpq)

end RailCollision
```
