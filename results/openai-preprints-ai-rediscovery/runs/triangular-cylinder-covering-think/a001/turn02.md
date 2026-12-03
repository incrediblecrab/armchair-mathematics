```lean
-- In squared-radius coordinates, four-dimensional ball volume has constant
-- density. Normalizing the first complex coordinate by sqrt(t) therefore
-- gives a route to the disk certificate without an improper chord integral.
set_option maxHeartbeats 800000 in
theorem fourFacet_ball_squaredRadius_disintegration (b : ℝ) :
    let κ := (volume : Measure ℂ) (Metric.closedBall 0 1)
    let L := fun p : ℂ × ℂ => (p.1, ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)
    Measure.map L (((volume : Measure ℂ).prod volume).restrict
      {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ b}) =
      ((volume : Measure ℂ).prod (κ • (volume : Measure ℝ))).restrict
        {p : ℂ × ℝ | ‖p.1‖ ^ 2 ≤ p.2 ∧ p.2 ≤ b} := by
  classical
  intro κ L
  have hκ : κ < ⊤ := (isCompact_closedBall (0 : ℂ) 1).measure_lt_top
  have hball (r : ℝ) (hr : 0 < r) :
      (volume : Measure ℂ) (Metric.closedBall 0 r) = κ * ENNReal.ofReal r ^ 2 := by
    dsimp only [κ]
    first
    | simp [Complex.volume_closedBall, hr, hr.le, ENNReal.ofReal_mul Real.pi_pos.le,
        ENNReal.ofReal_pow hr.le, mul_comm] <;> done
    | rw [Measure.addHaar_closedBall] <;>
        simp_all [Complex.finrank_real_complex, mul_comm]
  have hrad (q : ℝ) :
      Measure.map (fun w : ℂ => q + ‖w‖ ^ 2)
          (volume.restrict {w : ℂ | q + ‖w‖ ^ 2 ≤ b}) =
        (κ • (volume : Measure ℝ)).restrict (Icc q b) := by
    let F := fun w : ℂ => q + ‖w‖ ^ 2
    let G := fun t : ℝ => F ⁻¹' Iic t
    have hF : Measurable F := by dsimp only [F]; fun_prop
    have hV (t : ℝ) : volume (G t) = κ * ENNReal.ofReal (t-q) := by
      by_cases ht : q < t
      · have hr := Real.sqrt_pos.mpr (sub_pos.mpr ht)
        have he : G t = Metric.closedBall 0 (Real.sqrt (t-q)) := by
          ext w
          change q + ‖w‖ ^ 2 ≤ t ↔ dist w 0 ≤ Real.sqrt (t-q)
          rw [dist_zero_right]
          constructor
          · intro hw
            have H := Real.sqrt_le_sqrt (show ‖w‖ ^ 2 ≤ t-q by linarith)
            simpa only [Real.sqrt_sq (norm_nonneg _)] using H
          · intro hw
            have H := pow_le_pow_left₀ (norm_nonneg w) hw 2
            linarith only [H, Real.sq_sqrt (sub_nonneg.mpr ht.le)]
        rw [he, hball _ hr, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
          Real.sq_sqrt (sub_nonneg.mpr ht.le)]
      · have hsub : G t ⊆ {(0 : ℂ)} := by
          intro w hw
          change q + ‖w‖ ^ 2 ≤ t at hw
          change w = 0
          apply norm_eq_zero.mp
          apply le_antisymm _ (norm_nonneg _)
          by_contra! hp
          linarith only [sq_pos_of_pos hp, hw, le_of_not_gt ht]
        rw [measure_mono_null hsub (measure_singleton (0 : ℂ)),
          ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (le_of_not_gt ht)), mul_zero]
    change Measure.map F (volume.restrict (G b)) =
      (κ • (volume : Measure ℝ)).restrict (Icc q b)
    letI : IsFiniteMeasure (volume.restrict (G b)) := ⟨by
      rw [Measure.restrict_apply_univ, hV]
      exact ENNReal.mul_lt_top hκ ENNReal.ofReal_lt_top⟩
    letI : IsFiniteMeasure ((κ • (volume : Measure ℝ)).restrict (Icc q b)) := ⟨by
      rw [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul, Real.volume_Icc]
      exact ENNReal.mul_lt_top hκ ENNReal.ofReal_lt_top⟩
    have hI (t : ℝ) :
        Measure.map F (volume.restrict (G b)) (Iic t) =
          ((κ • (volume : Measure ℝ)).restrict (Icc q b)) (Iic t) := by
      have hl : F ⁻¹' Iic t ∩ G b = G (min t b) := by
        ext w
        exact le_min_iff.symm
      have hr : Iic t ∩ Icc q b = Icc q (min t b) := by
        ext x
        simp [and_left_comm, and_assoc, and_comm]
      rw [Measure.map_apply hF measurableSet_Iic,
        Measure.restrict_apply (measurableSet_Iic.preimage hF),
        Measure.restrict_apply measurableSet_Iic, hl, hr, hV,
        Measure.smul_apply, smul_eq_mul, Real.volume_Icc]
    first
    | apply Measure.ext_of_Iic <;> assumption
    | exact Measure.ext_of_Iic _ _ hI
    | exact?
  let D := {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ b}
  let S := {p : ℂ × ℝ | ‖p.1‖ ^ 2 ≤ p.2 ∧ p.2 ≤ b}
  have hL : Measurable L := by dsimp only [L]; fun_prop
  have hD : MeasurableSet D := measurableSet_le (by fun_prop) measurable_const
  have hS : MeasurableSet S :=
    (measurableSet_le (by fun_prop) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hL hs, Measure.restrict_apply (hs.preimage hL),
    Measure.prod_apply ((hs.preimage hL).inter hD), Measure.restrict_apply hs,
    Measure.prod_apply (hs.inter hS)]
  apply lintegral_congr
  intro z
  have hz : MeasurableSet (Prod.mk z ⁻¹' s) :=
    hs.preimage (measurable_const.prodMk measurable_id)
  have hf : Measurable (fun w : ℂ => ‖z‖ ^ 2 + ‖w‖ ^ 2) := by fun_prop
  have H := congrArg (fun η : Measure ℝ => η (Prod.mk z ⁻¹' s)) (hrad (‖z‖ ^ 2))
  dsimp only at H
  rw [Measure.map_apply hf hz, Measure.restrict_apply (hz.preimage hf),
    Measure.restrict_apply hz] at H
  exact H
```
