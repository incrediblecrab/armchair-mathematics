```lean
open scoped ENNReal

theorem moving_section_intercept_charge
    (E : Set (ℝ × (ℝ × ℝ))) (hE : MeasurableSet E)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B)
    (p q : ℝ) (W : ℝ → ℝ≥0∞) (hW : Measurable W) :
    (∫⁻ t : ℝ, W t * volume {z : ℝ × ℝ | (t,z) ∈ E ∧
      (z.1-p*t,z.2-q*t) ∈ B}) =
    ∫⁻ z in B, ∫⁻ t in {t : ℝ | (t,(z.1+p*t,z.2+q*t)) ∈ E}, W t := by
  classical
  let d (t : ℝ) : ℝ × ℝ := (p*t,q*t)
  let f (t : ℝ) (z : ℝ × ℝ) :=
    E.indicator (fun k => W k.1) (t,z+d t)
  have hc : Continuous (fun k : ℝ × (ℝ × ℝ) => (k.1,k.2+d k.1)) := by
    dsimp [d]
    fun_prop
  have hf : Measurable (Function.uncurry f) :=
    ((hW.comp measurable_fst).indicator hE).comp hc.measurable
  have section_eq (t : ℝ) :
      W t * volume {z : ℝ × ℝ | (t,z) ∈ E ∧ (z.1-p*t,z.2-q*t) ∈ B} =
        ∫⁻ z in B, f t z := by
    let R := (fun z : ℝ × ℝ => (t,z+d t)) ⁻¹' E
    let Q := (Prod.mk t ⁻¹' E) ∩ ((fun z : ℝ × ℝ => z-d t) ⁻¹' B)
    have hR : MeasurableSet R := hE.preimage (by dsimp [d]; fun_prop)
    have hQ : MeasurableSet Q :=
      (hE.preimage (measurable_const.prodMk measurable_id)).inter
        (hB.preimage (measurable_id.sub measurable_const))
    have he : R ∩ B = (fun z : ℝ × ℝ => z+d t) ⁻¹' Q := by
      ext z
      change ((t,z+d t) ∈ E ∧ z ∈ B) ↔ ((t,z+d t) ∈ E ∧ z+d t-d t ∈ B)
      simp
    have mp : MeasurePreserving (fun z : ℝ × ℝ => z+d t) volume volume := by
      first | exact measurePreserving_add_right volume (d t)
            | exact measurePreserving_add_right (d t)
            | exact?
    have hm : volume (R ∩ B) = volume Q := by
      rw [he]
      first | exact mp.measure_preimage hQ.nullMeasurableSet
            | exact mp.measure_preimage hQ
    change W t * volume Q = ∫⁻ z in B, R.indicator (fun _ => W t) z
    rw [lintegral_indicator hR, lintegral_const, Measure.restrict_apply_univ,
      Measure.restrict_apply hR, hm]
  calc
    _ = ∫⁻ t : ℝ, ∫⁻ z in B, f t z :=
      lintegral_congr_ae (Filter.Eventually.of_forall section_eq)
    _ = ∫⁻ z in B, ∫⁻ t : ℝ, f t z := by
      first | exact lintegral_lintegral_swap hf.aemeasurable
            | exact lintegral_lintegral_swap hf
    _ = _ := by
      apply lintegral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      have hm : Measurable (fun t : ℝ => (t,z+d t)) := by
        dsimp [d]
        fun_prop
      change (∫⁻ t, ((fun t : ℝ => (t,z+d t)) ⁻¹' E).indicator W t) = _
      rw [lintegral_indicator (hE.preimage hm)]

private theorem oppositeEdge_weighted_rectangle_mass :
    (1 : ℝ≥0∞) = ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (1 / max t (1-t)) *
      volume (Icc (-(1-t)) (1-t) ×ˢ Icc (-t) t) := by
  let g (t : ℝ) := 4 * min t (1-t)
  have hc : Continuous g :=
    continuous_const.mul (continuous_id.min (continuous_const.sub continuous_id))
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ g t :=
    mul_nonneg (by norm_num) (le_min ht.1 (sub_nonneg.mpr ht.2))
  have h₁ : (∫ t in (0:ℝ)..(1/2), g t) = ∫ t : ℝ in 0..(1/2), 4*t^1 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at ht
    simp [g,min_eq_left (show t ≤ 1-t by linarith [ht.2])]
  have h₂ : (∫ t in (1/2:ℝ)..1, g t) = ∫ t : ℝ in (1/2)..1, 4-4*t^1 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at ht
    simp only [g,min_eq_right (show 1-t ≤ t by linarith [ht.1]), pow_one]
    ring
  have he : (∫ t in (0:ℝ)..1, g t) = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1/2))
      (hc.intervalIntegrable (1/2) 1), h₁, h₂]
    simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
      [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_pow,
       intervalIntegral.integral_const, smul_eq_mul] <;> norm_num
  have hae : ∀ᵐ t : ℝ ∂volume.restrict (Icc (0:ℝ) 1), 0 ≤ g t := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with t ht
    exact hg t ht
  calc
    (1 : ℝ≥0∞) = ENNReal.ofReal (∫ t in Icc (0:ℝ) 1, g t) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, he]
      simp
    _ = ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (g t) :=
      ofReal_integral_eq_lintegral_ofReal hc.continuousOn.integrableOn_Icc hae
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with t ht
      have hm : 0 < max t (1-t) := by
        linarith only [le_max_left t (1-t), le_max_right t (1-t)]
      change _ = _ * (volume.prod volume) _
      simp only [Measure.prod_prod, Real.volume_Icc]
      rw [← ENNReal.ofReal_mul (show 0 ≤ (1-t) - -(1-t) by linarith [ht.2]),
        ← ENNReal.ofReal_mul (one_div_nonneg.mpr hm.le)]
      congr 1
      dsimp only [g]
      rcases le_total t (1-t) with h | h
      · rw [min_eq_left h, max_eq_right h]
        field_simp [show 1-t ≠ 0 by linarith] <;> ring
      · rw [min_eq_right h, max_eq_left h]
        field_simp [show t ≠ 0 by linarith] <;> ring

/-- A one-fold cover inequality with actual transverse line charges, rather
than charging a repair's entire intercept area at every height. Each summand
on the right is exactly the left side of `oppositeEdge_transverse_repair_mass`. -/
theorem oppositeEdge_mixed_intercept_price {m : ℕ}
    (X Y : Set (ℝ × ℝ)) (hX : MeasurableSet X) (hY : MeasurableSet Y)
    (B : Fin m → Set (ℝ × ℝ)) (hB : ∀ i, MeasurableSet (B i)) (p q : Fin m → ℝ)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∀ x y : ℝ, |x| ≤ 1-t → |y| ≤ t →
      (t,x) ∈ X ∨ (t,y) ∈ Y ∨ ∃ i, (x-p i*t,y-q i*t) ∈ B i) :
    (1 : ℝ≥0∞) ≤ 2 * volume X + 2 * volume Y +
      ∑ i, ∫⁻ z in B i, ∫⁻ t in {t : ℝ | t ∈ Icc 0 1 ∧
        |z.1+p i*t| ≤ 1-t ∧ |z.2+q i*t| ≤ t},
        ENNReal.ofReal (1 / max t (1-t)) := by
  classical
  let W (t : ℝ) := ENNReal.ofReal (1 / max t (1-t))
  have pos (t : ℝ) : 0 < max t (1-t) := by
    linarith only [le_max_left t (1-t), le_max_right t (1-t)]
  have hw : Continuous (fun t : ℝ => 1 / max t (1-t)) :=
    continuous_const.div (continuous_id.max (continuous_const.sub continuous_id))
      (fun t => (pos t).ne')
  have hW : Measurable W := ENNReal.continuous_ofReal.measurable.comp hw.measurable
  let ν := (volume : Measure (ℝ × (ℝ × ℝ))).withDensity (fun k => W k.1)
  have slice (C : Set (ℝ × (ℝ × ℝ))) (hC : MeasurableSet C) :
      ν C = ∫⁻ t : ℝ, W t * volume (Prod.mk t ⁻¹' C) := by
    let F := C.indicator (fun k => W k.1)
    have hF : Measurable F := (hW.comp measurable_fst).indicator hC
    calc
      ν C = ∫⁻ k in C, W k.1 := by
        first | exact withDensity_apply _ hC | exact?
      _ = ∫⁻ k, F k := (lintegral_indicator hC _).symm
      _ = ∫⁻ t : ℝ, ∫⁻ z : ℝ × ℝ, F (t,z) := by
        first | exact lintegral_prod _ hF.aemeasurable | exact lintegral_prod _ hF
      _ = _ := by
        apply lintegral_congr_ae
        apply Filter.Eventually.of_forall
        intro t
        change (∫⁻ z, (Prod.mk t ⁻¹' C).indicator (fun _ => W t) z) = _
        rw [lintegral_indicator (hC.preimage (measurable_const.prodMk measurable_id))]
        simp
  let I (r : ℝ) := Icc (-r) r
  have width (t r : ℝ) (hr : r ≤ max t (1-t)) : W t * volume (I r) ≤ 2 := by
    calc
      _ = ENNReal.ofReal ((r - -r) / max t (1-t)) := by
        dsimp only [W,I]
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (one_div_nonneg.mpr (pos t).le)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal ((div_le_iff₀ (pos t)).2 (by linarith))
      _ = _ := by norm_num
  let E := {k : ℝ × (ℝ × ℝ) | k.1 ∈ Icc 0 1 ∧ |k.2.1| ≤ 1-k.1 ∧ |k.2.2| ≤ k.1}
  let Cx := {k : ℝ × (ℝ × ℝ) | (k.1,k.2.1) ∈ X ∧ k.2.2 ∈ I k.1}
  let Cy := {k : ℝ × (ℝ × ℝ) | k.2.1 ∈ I (1-k.1) ∧ (k.1,k.2.2) ∈ Y}
  let D (i : Fin m) := {k : ℝ × (ℝ × ℝ) | k ∈ E ∧
    (k.2.1-p i*k.1,k.2.2-q i*k.1) ∈ B i}
  have hE : MeasurableSet E := by
    apply MeasurableSet.inter (measurableSet_Icc.preimage measurable_fst)
    apply MeasurableSet.inter <;> apply measurableSet_le <;> fun_prop
  have band (g r : ℝ × (ℝ × ℝ) → ℝ) (hg : Measurable g) (hr : Measurable r) :
      MeasurableSet {k | g k ∈ I (r k)} :=
    (measurableSet_le hr.neg hg).inter (measurableSet_le hg hr)
  have hCx : MeasurableSet Cx :=
    (hX.preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
      (band _ _ (by fun_prop) (by fun_prop))
  have hCy : MeasurableSet Cy :=
    (band _ _ (by fun_prop) (by fun_prop)).inter
      (hY.preimage (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hD (i : Fin m) : MeasurableSet (D i) := hE.inter ((hB i).preimage (by fun_prop))
  have hmass : 1 ≤ ν E := by
    rw [slice E hE, oppositeEdge_weighted_rectangle_mass]
    calc
      _ = ∫⁻ t in Icc (0:ℝ) 1, W t * volume (Prod.mk t ⁻¹' E) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
          (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with t ht
        have h : Prod.mk t ⁻¹' E = I (1-t) ×ˢ I t := by
          ext z
          simp [E,I,ht,abs_le]
        rw [h]
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  have charge (C : Set (ℝ × (ℝ × ℝ))) (Z : Set (ℝ × ℝ))
      (hC : MeasurableSet C) (hZ : MeasurableSet Z)
      (hs : ∀ t : ℝ, W t * volume (Prod.mk t ⁻¹' C) ≤
        2 * volume (Prod.mk t ⁻¹' Z)) : ν C ≤ 2 * volume Z := by
    have hv : (∫⁻ t : ℝ, volume (Prod.mk t ⁻¹' Z)) = volume Z :=
      (Measure.prod_apply hZ).symm
    rw [slice C hC, ← hv]
    calc
      _ ≤ ∫⁻ t : ℝ, 2 * volume (Prod.mk t ⁻¹' Z) := lintegral_mono hs
      _ = _ := by
        first | exact lintegral_const_mul' _ _ (by norm_num)
              | apply lintegral_const_mul <;> first | fun_prop | exact?
  have cx : ν Cx ≤ 2 * volume X := by
    apply charge _ _ hCx hX
    intro t
    change W t * (volume.prod volume) ((Prod.mk t ⁻¹' X) ×ˢ I t) ≤ _
    rw [Measure.prod_prod, mul_left_comm, ← mul_assoc, mul_comm (volume (Prod.mk t ⁻¹' X))]
    first
    | simpa [mul_assoc,mul_comm,mul_left_comm] using
        (mul_le_mul_right' (width t t (le_max_left _ _)) (volume (Prod.mk t ⁻¹' X)))
    | exact?
  have cy : ν Cy ≤ 2 * volume Y := by
    apply charge _ _ hCy hY
    intro t
    change W t * (volume.prod volume) (I (1-t) ×ˢ (Prod.mk t ⁻¹' Y)) ≤ _
    rw [Measure.prod_prod, ← mul_assoc]
    exact mul_le_mul_right' (width t (1-t) (le_max_right _ _)) _
  have sub : E ⊆ (Cx ∪ Cy) ∪ ⋃ i, D i := by
    rintro ⟨t,x,y⟩ h
    rcases hc t h.1 x y h.2.1 h.2.2 with h₁ | h₂ | ⟨i,hi⟩
    · exact Or.inl (Or.inl ⟨h₁,abs_le.mp h.2.2⟩)
    · exact Or.inl (Or.inr ⟨abs_le.mp h.2.1,h₂⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨i,h,hi⟩)
  calc
    (1 : ℝ≥0∞) ≤ ν ((Cx ∪ Cy) ∪ ⋃ i, D i) := hmass.trans (measure_mono sub)
    _ ≤ ν (Cx ∪ Cy) + ν (⋃ i, D i) := measure_union_le _ _
    _ ≤ (ν Cx + ν Cy) + ∑ i, ν (D i) :=
      add_le_add (measure_union_le _ _) (by simpa only [tsum_fintype] using
        (measure_iUnion_le (μ := ν) D))
    _ ≤ _ := by
      apply add_le_add (add_le_add cx cy)
      apply Finset.sum_le_sum
      intro i _
      apply le_of_eq
      rw [slice _ (hD i)]
      exact moving_section_intercept_charge E hE (B i) (hB i) (p i) (q i) W hW
```
