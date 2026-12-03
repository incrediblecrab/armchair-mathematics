import Mathlib

open Set MeasureTheory

namespace Problem

abbrev Space := EuclideanSpace ℝ (Fin 3)

def IsConvexBody (K : Set Space) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def projection (u z : Space) : Space := z - (inner ℝ u z) • u

noncomputable def area (B : Set Space) : ℝ := (Measure.euclideanHausdorffMeasure 2 B).toReal

noncomputable def shadowArea (K : Set Space) (u : Space) : ℝ := area (projection u '' K)

noncomputable def minShadowArea (K : Set Space) : ℝ :=
  sInf {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea K u}

structure Cylinder where
  axis : Space
  base : Set Space
  unit_axis : ‖axis‖ = 1
  perpendicular : ∀ z ∈ base, inner ℝ axis z = 0
  measurable : MeasurableSet base
  finite_area : Measure.euclideanHausdorffMeasure 2 base ≠ ⊤

def Cylinder.carrier (c : Cylinder) : Set Space :=
  {z | ∃ b ∈ c.base, ∃ r : ℝ, z = b + r • c.axis}

def Covers (K : Set Space) {m : ℕ} (c : Fin m → Cylinder) : Prop :=
  ∀ z ∈ K, ∃ i : Fin m, z ∈ (c i).carrier

noncomputable def totalArea {m : ℕ} (c : Fin m → Cylinder) : ℝ :=
  ∑ i : Fin m, area (c i).base

def P : Prop :=
  ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
    Covers K c → minShadowArea K / 2 ≤ totalArea c


noncomputable def certSection (ρ : ℝ → ENNReal) (n t y x : ℝ) : ENNReal :=
  if |x| < n * (1 - t) / 2 ∧ |y| < n * t / 2 then
    ρ ((n / 4) ^ 2 - y ^ 2 - (t - 1 / 2) ^ 2 - x ^ 2)
  else 0

theorem certSection_measurable (ρ : ℝ → ENNReal) (hm : Measurable ρ) (n t : ℝ) :
    Measurable (fun p : ℝ × ℝ => certSection ρ n t p.1 p.2) := by
  unfold certSection
  apply Measurable.ite
  · apply MeasurableSet.inter <;> apply measurableSet_lt <;> fun_prop
  · exact hm.comp (show Measurable (fun p : ℝ × ℝ =>
      (n / 4) ^ 2 - p.1 ^ 2 - (t - 1 / 2) ^ 2 - p.2 ^ 2) by fun_prop)
  · exact measurable_const

theorem certSection_lower_fiber (ρ : ℝ → ENNReal)
    (hz : ∀ q ≤ 0, ρ q = 0)
    (hl : ∀ q : ℝ, (∫⁻ x : ℝ, ρ (q - x ^ 2)) = if 0 < q then 1 else 0)
    {n t : ℝ} (hn : 2 ≤ n) (ht : t ≤ 1 / 2) (y : ℝ) :
    (∫⁻ x : ℝ, certSection ρ n t y x) =
      (Ioo (-(n * t / 2)) (n * t / 2)).indicator (fun _ => (1 : ENNReal)) y := by
  have hd : 0 ≤ 1 / 2 - t := sub_nonneg.mpr ht
  by_cases hy : |y| < n * t / 2
  · rw [Set.indicator_of_mem (abs_lt.mp hy)]
    have hs : |y| + (1 / 2 - t) < n / 4 := by
      nlinarith [mul_nonneg hd (show 0 ≤ n / 2 - 1 by linarith)]
    have hq : 0 < (n / 4) ^ 2 - y ^ 2 - (t - 1 / 2) ^ 2 := by
      have hh := mul_pos (sub_pos.mpr hs)
        (show 0 < n / 4 + (|y| + (1 / 2 - t)) by linarith [abs_nonneg y])
      nlinarith only [hh, sq_abs y, mul_nonneg (abs_nonneg y) hd]
    calc
      _ = ∫⁻ x : ℝ, ρ ((n / 4) ^ 2 - y ^ 2 - (t - 1 / 2) ^ 2 - x ^ 2) := by
        apply lintegral_congr
        intro x
        by_cases hx : |x| < n * (1 - t) / 2
        · simp [certSection, hx, hy]
        · rw [certSection, if_neg (fun h => hx h.1)]
          apply Eq.symm
          apply hz
          have hxR : n / 4 ≤ |x| := by
            nlinarith [le_of_not_gt hx, mul_nonneg (show 0 ≤ n by linarith) hd]
          have hh := mul_nonneg (sub_nonneg.mpr hxR)
            (show 0 ≤ |x| + n / 4 by linarith [abs_nonneg x])
          nlinarith only [hh, sq_abs x, sq_nonneg y, sq_nonneg (t - 1 / 2)]
      _ = 1 := (hl _).trans (if_pos hq)
  · rw [Set.indicator_of_notMem (show y ∉ Ioo (-(n * t / 2)) (n * t / 2) from
      fun h => hy (abs_lt.mpr h))]
    simp [certSection, hy]

theorem certSection_lower_integral (ρ : ℝ → ENNReal)
    (hz : ∀ q ≤ 0, ρ q = 0)
    (hl : ∀ q : ℝ, (∫⁻ x : ℝ, ρ (q - x ^ 2)) = if 0 < q then 1 else 0)
    {n t : ℝ} (hn : 2 ≤ n) (ht : t ≤ 1 / 2) :
    (∫⁻ y : ℝ, ∫⁻ x : ℝ, certSection ρ n t y x) = ENNReal.ofReal (n * t) := by
  simp_rw [certSection_lower_fiber ρ hz hl hn ht]
  rw [lintegral_indicator measurableSet_Ioo]
  simp only [lintegral_const, Measure.restrict_apply_univ, one_mul, Real.volume_Ioo]
  congr 1 <;> ring

theorem certSection_integral (ρ : ℝ → ENNReal) (hm : Measurable ρ)
    (hz : ∀ q ≤ 0, ρ q = 0)
    (hl : ∀ q : ℝ, (∫⁻ x : ℝ, ρ (q - x ^ 2)) = if 0 < q then 1 else 0)
    {n : ℝ} (hn : 2 ≤ n) (t : ℝ) :
    (∫⁻ p : ℝ × ℝ, certSection ρ n t p.1 p.2) =
      ENNReal.ofReal (n * min t (1 - t)) := by
  have hm' := (certSection_measurable ρ hm n t).aemeasurable (μ := volume)
  by_cases ht : t ≤ 1 / 2
  · rw [min_eq_left (by linarith : t ≤ 1 - t)]
    exact (lintegral_prod _ hm').trans (certSection_lower_integral ρ hz hl hn ht)
  · rw [min_eq_right (by linarith : 1 - t ≤ t)]
    calc
      _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, certSection ρ n t y x := lintegral_prod_symm _ hm'
      _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, certSection ρ n (1 - t) x y := by
        apply lintegral_congr
        intro x
        apply lintegral_congr
        intro y
        have h1 : 1 - (1 - t) = t := by ring
        have h2 : (n / 4) ^ 2 - y ^ 2 - (t - 1 / 2) ^ 2 - x ^ 2 =
            (n / 4) ^ 2 - x ^ 2 - ((1 - t) - 1 / 2) ^ 2 - y ^ 2 := by ring
        by_cases hx : |x| < n * (1 - t) / 2 <;> by_cases hy : |y| < n * t / 2 <;>
          simp [certSection, h1, hx, hy, h2]
      _ = _ := certSection_lower_integral ρ hz hl hn (by linarith)

theorem cert_tent_mass {n : ℝ} (hn : 0 ≤ n) :
    (∫⁻ t : ℝ, ENNReal.ofReal (n * min t (1 - t))) = ENNReal.ofReal (n / 4) := by
  have hlo : (∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (n * t)) =
      ENNReal.ofReal (n / 8) := by
    have hi : IntegrableOn (fun t : ℝ => n * t) (Icc (0 : ℝ) (1 / 2)) :=
      (show Continuous (fun t : ℝ => n * t) by fun_prop).integrableOn_Icc
    have hi' := hi.mono_set (show Ioc (0 : ℝ) (1 / 2) ⊆ Icc 0 (1 / 2) from
      fun _ h => ⟨h.1.le, h.2⟩)
    have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc 0 (1 / 2))]
        (fun t : ℝ => n * t) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioc (a := 0) (b := 1 / 2))] with t ht
      exact mul_nonneg hn ht.1.le
    rw [← ofReal_integral_eq_lintegral_ofReal hi' hnn,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      intervalIntegral.integral_const_mul, integral_id]
    congr 1 <;> ring
  have hup : (∫⁻ t in Ioc (1 / 2 : ℝ) 1, ENNReal.ofReal (n * (1 - t))) =
      ENNReal.ofReal (n / 8) := by
    have hi : IntegrableOn (fun t : ℝ => n * (1 - t)) (Icc (1 / 2 : ℝ) 1) :=
      (show Continuous (fun t : ℝ => n * (1 - t)) by fun_prop).integrableOn_Icc
    have hi' := hi.mono_set (show Ioc (1 / 2 : ℝ) 1 ⊆ Icc (1 / 2) 1 from
      fun _ h => ⟨h.1.le, h.2⟩)
    have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc (1 / 2) 1)]
        (fun t : ℝ => n * (1 - t)) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioc (a := 1 / 2) (b := 1))] with t ht
      exact mul_nonneg hn (sub_nonneg.mpr ht.2)
    have ha : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (1 / 2) 1 :=
      continuous_const.intervalIntegrable _ _
    have hb : IntervalIntegrable (fun t : ℝ => t) volume (1 / 2) 1 :=
      continuous_id.intervalIntegrable _ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi' hnn,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ha hb,
      intervalIntegral.integral_const, integral_id]
    congr 1 <;> norm_num <;> ring
  let L := (Ioc (0 : ℝ) (1 / 2)).indicator (fun t => ENNReal.ofReal (n * t))
  let U := (Ioc (1 / 2 : ℝ) 1).indicator (fun t => ENNReal.ofReal (n * (1 - t)))
  have hL : Measurable L :=
    (show Measurable (fun t : ℝ => ENNReal.ofReal (n * t)) by fun_prop).indicator measurableSet_Ioc
  have hs (t : ℝ) : ENNReal.ofReal (n * min t (1 - t)) = L t + U t := by
    dsimp only [L, U]
    by_cases ht : t ≤ 1 / 2
    · rw [min_eq_left (by linarith : t ≤ 1 - t),
        Set.indicator_of_notMem (show t ∉ Ioc (1 / 2 : ℝ) 1 from fun h => (not_lt_of_ge ht) h.1),
        add_zero]
      by_cases h0 : 0 < t
      · rw [Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) (1 / 2) from ⟨h0, ht⟩)]
      · rw [Set.indicator_of_notMem (show t ∉ Ioc (0 : ℝ) (1 / 2) from fun h => h0 h.1)]
        exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hn (le_of_not_gt h0))
    · rw [min_eq_right (by linarith : 1 - t ≤ t),
        Set.indicator_of_notMem (show t ∉ Ioc (0 : ℝ) (1 / 2) from fun h => ht h.2), zero_add]
      by_cases h1 : t ≤ 1
      · rw [Set.indicator_of_mem (show t ∈ Ioc (1 / 2 : ℝ) 1 from ⟨lt_of_not_ge ht, h1⟩)]
      · rw [Set.indicator_of_notMem (show t ∉ Ioc (1 / 2 : ℝ) 1 from fun h => h1 h.2)]
        exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hn (by linarith))
  calc
    _ = ∫⁻ t : ℝ, L t + U t := lintegral_congr hs
    _ = _ := by
      rw [lintegral_add_left hL]
      simp only [L, U, lintegral_indicator measurableSet_Ioc, hlo, hup]
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ n / 8) (by positivity : 0 ≤ n / 8)]
      congr 1 <;> ring

abbrev CertYX := WithLp 2 (ℝ × ℝ)
abbrev CertTYX := WithLp 2 (ℝ × CertYX)

noncomputable def certFrameExists : CertTYX ≃ₗᵢ[ℝ] Space := by
  have h2 : Module.finrank ℝ CertYX = 2 := calc
    _ = Module.finrank ℝ (ℝ × ℝ) := (WithLp.linearEquiv 2 ℝ _).finrank_eq
    _ = 2 := by simp [Module.finrank_prod]
  have h3 : Module.finrank ℝ CertTYX = 3 := calc
    _ = Module.finrank ℝ (ℝ × CertYX) := (WithLp.linearEquiv 2 ℝ _).finrank_eq
    _ = 3 := by simp [Module.finrank_prod, h2]
  exact ((stdOrthonormalBasis ℝ CertTYX).reindex (finCongr h3)).repr

noncomputable def certPoint (E : CertTYX ≃ₗᵢ[ℝ] Space) (t y x : ℝ) : Space :=
  E (WithLp.toLp 2 (t, WithLp.toLp 2 (y, x)))

noncomputable def certCenter (E : CertTYX ≃ₗᵢ[ℝ] Space) : Space :=
  E (WithLp.toLp 2 ((1 / 2 : ℝ), (0 : CertYX)))

theorem cert_frame_norm (E : CertTYX ≃ₗᵢ[ℝ] Space) (t y x : ℝ) :
    ‖certPoint E t y x - certCenter E‖ ^ 2 = (t - 1 / 2) ^ 2 + (y ^ 2 + x ^ 2) := by
  unfold certPoint certCenter
  rw [← E.map_sub, E.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  change ‖t - 1 / 2‖ ^ 2 + ‖WithLp.toLp 2 (y, x) - (0 : CertYX)‖ ^ 2 = _
  rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2]
  change ‖t - 1 / 2‖ ^ 2 + (‖y‖ ^ 2 + ‖x‖ ^ 2) = _
  simp only [Real.norm_eq_abs, sq_abs]

theorem cert_frame_integral (E : CertTYX ≃ₗᵢ[ℝ] Space) (f : Space → ENNReal)
    (hf : Measurable f) :
    (∫⁻ t : ℝ, ∫⁻ p : ℝ × ℝ, f (certPoint E t p.1 p.2)) = ∫⁻ z, f z := by
  let G := fun z : ℝ × CertYX => E (WithLp.toLp 2 z)
  have hg : Measurable G :=
    E.continuous.measurable.comp (WithLp.prod_continuous_toLp 2 ℝ CertYX).measurable
  calc
    _ = ∫⁻ t : ℝ, ∫⁻ v : CertYX, f (G (t, v)) := by
      apply lintegral_congr
      intro t
      have hh : Measurable (fun v : CertYX => f (G (t, v))) :=
        (hf.comp hg).comp (show Measurable (fun v : CertYX => (t, v)) by fun_prop)
      exact (WithLp.volume_preserving_toLp ℝ ℝ).lintegral_comp hh
    _ = ∫⁻ z : ℝ × CertYX, f (G z) := (lintegral_prod _ (hf.comp hg).aemeasurable).symm
    _ = ∫⁻ z : CertTYX, f (E z) :=
      (WithLp.volume_preserving_toLp ℝ CertYX).lintegral_comp (hf.comp E.continuous.measurable)
    _ = _ := E.measurePreserving.lintegral_comp hf

noncomputable def certOpenTet (E : CertTYX ≃ₗᵢ[ℝ] Space) (n : ℝ) : Set Space :=
  {z | |(E.symm z).ofLp.2.ofLp.2| < n * (1 - (E.symm z).ofLp.1) / 2 ∧
       |(E.symm z).ofLp.2.ofLp.1| < n * (E.symm z).ofLp.1 / 2}

theorem certOpenTet_measurable (E : CertTYX ≃ₗᵢ[ℝ] Space) (n : ℝ) :
    MeasurableSet (certOpenTet E n) := by
  have h : Continuous (fun z : Space => (E.symm z).ofLp) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ CertYX).continuous.comp E.symm.continuous
  have h' : Continuous (fun z : Space => (E.symm z).ofLp.2.ofLp) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).continuous.comp h.snd
  exact ((isOpen_lt h'.snd.abs ((continuous_const.mul (continuous_const.sub h.fst)).div_const 2)).inter
    (isOpen_lt h'.fst.abs ((continuous_const.mul h.fst).div_const 2))).measurableSet

theorem certPoint_mem (E : CertTYX ≃ₗᵢ[ℝ] Space) (n t y x : ℝ) :
    certPoint E t y x ∈ certOpenTet E n ↔ |x| < n * (1 - t) / 2 ∧ |y| < n * t / 2 := by
  simp [certPoint, certOpenTet]

theorem cert_tetrahedron_mass (E : CertTYX ≃ₗᵢ[ℝ] Space)
    (ρ : ℝ → ENNReal) (hm : Measurable ρ)
    (hz : ∀ q ≤ 0, ρ q = 0)
    (hl : ∀ q : ℝ, (∫⁻ x : ℝ, ρ (q - x ^ 2)) = if 0 < q then 1 else 0)
    {n : ℝ} (hn : 2 ≤ n) :
    (volume.withDensity (fun z => ρ ((n / 4) ^ 2 - ‖z - certCenter E‖ ^ 2)))
      (certOpenTet E n) = ENNReal.ofReal (n / 4) := by
  let f := fun z : Space => ρ ((n / 4) ^ 2 - ‖z - certCenter E‖ ^ 2)
  let K := certOpenTet E n
  have hK : MeasurableSet K := certOpenTet_measurable E n
  have hf : Measurable f :=
    hm.comp (show Measurable (fun z : Space => (n / 4) ^ 2 - ‖z - certCenter E‖ ^ 2) by fun_prop)
  calc
    _ = ∫⁻ z, K.indicator f z := by
      rw [lintegral_indicator hK, MeasureTheory.withDensity_apply _ hK]
    _ = ∫⁻ t : ℝ, ∫⁻ p : ℝ × ℝ, K.indicator f (certPoint E t p.1 p.2) :=
      (cert_frame_integral E _ (hf.indicator hK)).symm
    _ = ∫⁻ t : ℝ, ∫⁻ p : ℝ × ℝ, certSection ρ n t p.1 p.2 := by
      apply lintegral_congr
      intro t
      apply lintegral_congr
      intro p
      by_cases h : |p.2| < n * (1 - t) / 2 ∧ |p.1| < n * t / 2
      · rw [Set.indicator_of_mem ((certPoint_mem E n t p.1 p.2).2 h), certSection, if_pos h]
        dsimp only [f]
        rw [cert_frame_norm]
        congr 1 <;> ring
      · rw [Set.indicator_of_notMem (show certPoint E t p.1 p.2 ∉ K from
          fun h' => h ((certPoint_mem E n t p.1 p.2).1 h')), certSection, if_neg h]
    _ = _ := by
      simp_rw [certSection_integral ρ hm hz hl hn]
      exact cert_tent_mass (by linarith)



end Problem
