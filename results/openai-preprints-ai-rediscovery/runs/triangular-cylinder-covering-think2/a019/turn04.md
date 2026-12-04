```lean
open scoped ENNReal

namespace RailCollision

private theorem translate (f : ℝ → ℝ≥0∞) (hf : Measurable f) (v : ℝ) :
    (∫⁻ x : ℝ, f (x + v)) = ∫⁻ y : ℝ, f y := by
  have h : MeasurePreserving (fun x : ℝ => x + v) volume volume :=
    measurePreserving_add_right volume v
  exact h.lintegral_comp hf

private theorem dilate (f : ℝ → ℝ≥0∞) (hf : Measurable f) (v : ℝ) (hv : v ≠ 0) :
    (∫⁻ x : ℝ, f (v * x)) = ENNReal.ofReal |v⁻¹| * ∫⁻ y : ℝ, f y := by
  have h : Measure.map (fun x : ℝ => v * x) volume =
      ENNReal.ofReal |v⁻¹| • (volume : Measure ℝ) := by
    first
    | exact Real.map_volume_mul_left hv
    | simpa [abs_inv] using Real.map_volume_mul_left hv
    | exact?
  have hm : Measurable (fun x : ℝ => v * x) := by fun_prop
  calc
    _ = ∫⁻ y : ℝ, f y ∂(Measure.map (fun x : ℝ => v * x) volume) :=
      (lintegral_map hf hm).symm
    _ = _ := by rw [h, lintegral_smul_measure] <;> rfl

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
    _ = _ := lintegral_mul_const _ ha

private theorem capped_row_collision
    (H : ℝ → ℝ → ℝ≥0∞) (hH : Measurable (fun z : ℝ × ℝ => H z.1 z.2))
    {η : ℝ} (hη : 0 < η) (e : ℝ → ℝ → ℝ≥0∞)
    (he : ∀ t ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioc (0:ℝ) t, e t s ≤ 1 ∧
      ENNReal.ofReal (1-t) * ENNReal.ofReal (1-t) * e t s ≤ H t s) :
    (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ s in Ioc (0:ℝ) t,
      ENNReal.ofReal (min t (1-t)/t) * e t s) ≤
      ENNReal.ofReal (2/η) * (∫⁻ t : ℝ, ∫⁻ s : ℝ, H t s) +
        ENNReal.ofReal η * ENNReal.ofReal η := by
  let C := ENNReal.ofReal (2/η)
  let J (t : ℝ) := ∫⁻ s : ℝ, H t s
  let tail := Ioc (1-η) (1:ℝ)
  let T := tail.indicator (fun _ : ℝ => ENNReal.ofReal η)
  have htM : MeasurableSet tail := measurableSet_Ioc
  have hTM : Measurable T := measurable_const.indicator htM
  have hjM : Measurable J := hH.lintegral_prod_right'
  have price (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      (∫⁻ s in Ioc (0:ℝ) t, ENNReal.ofReal (min t (1-t)/t) * e t s) ≤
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
          ENNReal.ofReal (min t (1-t)/t) * e t s ≤ C * H t s := by
        calc
          _ ≤ (C * (ENNReal.ofReal (1-t) * ENNReal.ofReal (1-t))) * e t s :=
            mul_le_mul_of_nonneg_right hcost zero_le
          _ = C * (ENNReal.ofReal (1-t) * ENNReal.ofReal (1-t) * e t s) :=
            mul_assoc _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (he t ht s hs).2 zero_le
      have hM : Measurable (fun s : ℝ => H t s) :=
        hH.comp (measurable_const.prodMk measurable_id)
      calc
        _ ≤ ∫⁻ s in Ioc (0:ℝ) t, C * H t s := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
          exact localBound s hs
        _ ≤ ∫⁻ s : ℝ, C * H t s := by
          first | exact lintegral_mono_measure Measure.restrict_le_self
                | exact lintegral_mono' Measure.restrict_le_self le_rfl
                | exact setLIntegral_le_lintegral _ _
        _ = C * J t := lintegral_const_mul _ hM
        _ ≤ _ := le_self_add
    · have hmem : t ∈ tail := ⟨by linarith, ht.2⟩
      have hnon : 0 ≤ min t (1-t)/t := div_nonneg (le_min ht0.le hw) ht0.le
      calc
        _ ≤ ∫⁻ _s in Ioc (0:ℝ) t, ENNReal.ofReal (min t (1-t)/t) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
          simpa using mul_le_mul_of_nonneg_left (he t ht s hs).1
            (zero_le : 0 ≤ ENNReal.ofReal (min t (1-t)/t))
        _ = ENNReal.ofReal (min t (1-t)/t) * ENNReal.ofReal t := by simp [Real.volume_Ioc]
        _ = ENNReal.ofReal (min t (1-t)) := by
          rw [← ENNReal.ofReal_mul hnon, div_mul_cancel₀ _ ht0.ne']
        _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (le_of_not_ge h))
        _ = T t := (Set.indicator_of_mem hmem (fun _ : ℝ => ENNReal.ofReal η)).symm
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
  have hm : Measurable (fun z : ℝ × ℝ => a (z.2-p*z.1) * b (z.2-q*z.1)) :=
    (ha.comp (by fun_prop)).mul (hb.comp (by fun_prop))
  rw [← transverse_row_product a b ha hb hpq]
  apply capped_row_collision (fun t s => a (s-p*t) * b (s-q*t)) hm hη
    (fun t s => f t s * g t s)
  intro t ht s hs
  constructor
  · calc
      _ ≤ (1 : ℝ≥0∞) * 1 := by
        gcongr <;> first | exact (hf t ht s hs).1 | exact (hg t ht s hs).1
      _ = _ := one_mul _
  · calc
      _ = (ENNReal.ofReal (1-t) * f t s) * (ENNReal.ofReal (1-t) * g t s) := by ac_rfl
      _ ≤ _ := by gcongr <;> first | exact (hf t ht s hs).2 | exact (hg t ht s hs).2

/-- All transverse repair pairs share a single endpoint allowance `η²`.
For separated slopes the sum in the bound is at most the squared total
footprint area divided by the separation, independently of the menu size. -/
theorem tetrahedral_mixed_menu_collision
    {m : ℕ} (p : Fin m → ℝ) (a : Fin m → ℝ → ℝ≥0∞) (ha : ∀ i, Measurable (a i))
    (E : Finset (Fin m × Fin m)) (hp : ∀ d ∈ E, p d.1 ≠ p d.2)
    {η : ℝ} (hη : 0 < η) (f : Fin m → ℝ → ℝ → ℝ≥0∞) (e : ℝ → ℝ → ℝ≥0∞)
    (hf : ∀ i t, t ∈ Ioc (0:ℝ) 1 → ∀ s ∈ Ioc (0:ℝ) t,
      ENNReal.ofReal (1-t) * f i t s ≤ a i (s-p i*t))
    (he : ∀ t ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioc (0:ℝ) t,
      e t s ≤ 1 ∧ e t s ≤ ∑ d ∈ E, f d.1 t s * f d.2 t s) :
    (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ s in Ioc (0:ℝ) t,
      ENNReal.ofReal (min t (1-t)/t) * e t s) ≤
      ENNReal.ofReal (2/η) * (∑ d ∈ E, (∫⁻ y : ℝ, a d.1 y) *
        (ENNReal.ofReal |(p d.1-p d.2)⁻¹| * ∫⁻ y : ℝ, a d.2 y)) +
      ENNReal.ofReal η * ENNReal.ofReal η := by
  classical
  let B (d : Fin m × Fin m) (t s : ℝ) :=
    a d.1 (s-p d.1*t) * a d.2 (s-p d.2*t)
  let H (t s : ℝ) := ∑ d ∈ E, B d t s
  have hm (d : Fin m × Fin m) : Measurable (fun z : ℝ × ℝ => B d z.1 z.2) := by
    dsimp only [B]
    exact ((ha d.1).comp (by fun_prop)).mul ((ha d.2).comp (by fun_prop))
  have hH : Measurable (fun z : ℝ × ℝ => H z.1 z.2) :=
    Finset.measurable_sum E (fun d _ => hm d)
  have bound (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) t) :
      e t s ≤ 1 ∧ ENNReal.ofReal (1-t) * ENNReal.ofReal (1-t) * e t s ≤ H t s := by
    refine ⟨(he t ht s hs).1, ?_⟩
    let W := ENNReal.ofReal (1-t)
    calc
      _ ≤ (W * W) * (∑ d ∈ E, f d.1 t s * f d.2 t s) :=
        mul_le_mul_of_nonneg_left (he t ht s hs).2 zero_le
      _ = ∑ d ∈ E, W * W * (f d.1 t s * f d.2 t s) := by rw [Finset.mul_sum]
      _ ≤ H t s := by
        apply Finset.sum_le_sum
        intro d _
        calc
          _ = (W * f d.1 t s) * (W * f d.2 t s) := by ac_rfl
          _ ≤ B d t s := by
            dsimp only [B, W]
            gcongr <;> first | exact hf d.1 t ht s hs | exact hf d.2 t ht s hs
  have lint (G : (Fin m × Fin m) → ℝ → ℝ≥0∞) (hG : ∀ d, Measurable (G d))
      (S : Finset (Fin m × Fin m)) :
      (∫⁻ x : ℝ, ∑ d ∈ S, G d x) = ∑ d ∈ S, ∫⁻ x : ℝ, G d x := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert d S hd ih =>
      simp only [Finset.sum_insert hd]
      rw [lintegral_add_left (hG d), ih]
  have hsum : (∫⁻ t : ℝ, ∫⁻ s : ℝ, H t s) =
      ∑ d ∈ E, (∫⁻ y : ℝ, a d.1 y) *
        (ENNReal.ofReal |(p d.1-p d.2)⁻¹| * ∫⁻ y : ℝ, a d.2 y) := by
    calc
      _ = ∫⁻ t : ℝ, ∑ d ∈ E, ∫⁻ s : ℝ, B d t s := by
        apply lintegral_congr_ae
        filter_upwards with t
        exact lint (fun d s => B d t s)
          (fun d => (hm d).comp (measurable_const.prodMk measurable_id)) E
      _ = ∑ d ∈ E, ∫⁻ t : ℝ, ∫⁻ s : ℝ, B d t s :=
        lint (fun d t => ∫⁻ s : ℝ, B d t s) (fun d => (hm d).lintegral_prod_right') E
      _ = _ := Finset.sum_congr rfl fun d hd =>
        transverse_row_product _ _ (ha d.1) (ha d.2) (hp d hd)
  simpa only [hsum] using capped_row_collision H hH hη e bound

end RailCollision
```
