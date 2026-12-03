```lean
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
  have hball (r : ℝ) :
      (volume : Measure ℂ) (Metric.closedBall 0 r) = κ * ENNReal.ofReal r ^ 2 := by
    simp [κ, Complex.volume_closedBall, mul_comm]
  have hrad (q : ℝ) :
      Measure.map (fun w : ℂ => q + ‖w‖ ^ 2)
          (volume.restrict {w : ℂ | q + ‖w‖ ^ 2 ≤ b}) =
        (κ • (volume : Measure ℝ)).restrict (Icc q b) := by
    let F := fun w : ℂ => q + ‖w‖ ^ 2
    let G := fun t : ℝ => F ⁻¹' Iic t
    have hF : Measurable F := by dsimp only [F]; fun_prop
    have hV (t : ℝ) : volume (G t) = κ * ENNReal.ofReal (t-q) := by
      by_cases ht : q < t
      · have he : G t = Metric.closedBall 0 (Real.sqrt (t-q)) := by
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
        rw [he, hball, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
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
      rw [Measure.restrict_apply_univ, smul_apply, smul_eq_mul, Real.volume_Icc]
      exact ENNReal.mul_lt_top hκ ENNReal.ofReal_lt_top⟩
    have hI (t : ℝ) :
        Measure.map F (volume.restrict (G b)) (Iic t) =
          ((κ • (volume : Measure ℝ)).restrict (Icc q b)) (Iic t) := by
      have hl : F ⁻¹' Iic t ∩ G b = G (min t b) := by
        ext w
        change (F w ≤ t ∧ F w ≤ b) ↔ F w ≤ min t b
        simp only [le_min_iff]
      have hr : Iic t ∩ Icc q b = Icc q (min t b) := by
        ext x
        simp [and_assoc, and_comm]
      rw [Measure.map_apply hF measurableSet_Iic,
        Measure.restrict_apply (measurableSet_Iic.preimage hF),
        Measure.restrict_apply measurableSet_Iic, hl, hr, hV,
        smul_apply, smul_eq_mul, Real.volume_Icc]
    apply Measure.ext_of_Iic
    exact hI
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
  have H : Measure.map (fun w : ℂ => ‖z‖ ^ 2 + ‖w‖ ^ 2)
        (volume.restrict {w : ℂ | ‖z‖ ^ 2 + ‖w‖ ^ 2 ≤ b}) (Prod.mk z ⁻¹' s) =
      ((κ • (volume : Measure ℝ)).restrict (Icc (‖z‖ ^ 2) b)) (Prod.mk z ⁻¹' s) :=
    congrArg (fun η : Measure ℝ => η (Prod.mk z ⁻¹' s)) (hrad (‖z‖ ^ 2))
  rw [Measure.map_apply hf hz, Measure.restrict_apply (hz.preimage hf),
    Measure.restrict_apply hz] at H
  exact H

theorem fourFacet_shell_disk_bounds (a b : ℝ) (s : Set ℂ) (hs : MeasurableSet s) :
    let κ := (volume : Measure ℂ) (Metric.closedBall 0 1)
    let k := κ * ENNReal.ofReal (b-a)
    let M := ((volume : Measure ℂ).prod (volume : Measure ℂ))
      {p : ℂ × ℂ | p.1 ∈ s ∧ a < ‖p.1‖^2 + ‖p.2‖^2 ∧ ‖p.1‖^2 + ‖p.2‖^2 ≤ b}
    volume (s ∩ {z : ℂ | ‖z‖^2 ≤ a}) * k ≤ M ∧
      M ≤ volume (s ∩ {z : ℂ | ‖z‖^2 ≤ b}) * k := by
  intro κ k M
  let V := (volume : Measure ℂ).prod (volume : Measure ℂ)
  let ν := (volume : Measure ℂ).prod (κ • (volume : Measure ℝ))
  let L := fun p : ℂ × ℂ => (p.1, ‖p.1‖^2 + ‖p.2‖^2)
  let D := {p : ℂ × ℂ | ‖p.1‖^2 + ‖p.2‖^2 ≤ b}
  let S := {p : ℂ × ℝ | ‖p.1‖^2 ≤ p.2 ∧ p.2 ≤ b}
  let R := s ×ˢ Ioc a b
  have hL : Measurable L := by dsimp only [L]; fun_prop
  have hR : MeasurableSet R := hs.prod measurableSet_Ioc
  have H : Measure.map L (V.restrict D) R = (ν.restrict S) R :=
    congrArg (fun η : Measure (ℂ × ℝ) => η R) (fourFacet_ball_squaredRadius_disintegration b)
  rw [Measure.map_apply hL hR, Measure.restrict_apply (hR.preimage hL),
    Measure.restrict_apply hR] at H
  have he : {p : ℂ × ℂ | p.1 ∈ s ∧ a < ‖p.1‖^2 + ‖p.2‖^2 ∧
      ‖p.1‖^2 + ‖p.2‖^2 ≤ b} = L ⁻¹' R ∩ D := by
    ext p
    change (p.1 ∈ s ∧ a < ‖p.1‖^2 + ‖p.2‖^2 ∧ ‖p.1‖^2 + ‖p.2‖^2 ≤ b) ↔
      (p.1 ∈ s ∧ a < ‖p.1‖^2 + ‖p.2‖^2 ∧ ‖p.1‖^2 + ‖p.2‖^2 ≤ b) ∧
        ‖p.1‖^2 + ‖p.2‖^2 ≤ b
    tauto
  have hm : M = ν (R ∩ S) :=
    (congrArg (fun U : Set (ℂ × ℂ) => V U) he).trans H
  let box (t : ℝ) := (s ∩ {z : ℂ | ‖z‖^2 ≤ t}) ×ˢ Ioc a b
  have hlo : box a ⊆ R ∩ S := by
    rintro ⟨z,t⟩ hp
    have hz : z ∈ s ∧ ‖z‖^2 ≤ a := hp.1
    have ht : a < t ∧ t ≤ b := hp.2
    exact ⟨⟨hz.1, ht⟩, hz.2.trans ht.1.le, ht.2⟩
  have hhi : R ∩ S ⊆ box b := by
    rintro ⟨z,t⟩ hp
    have hz : z ∈ s ∧ t ∈ Ioc a b := hp.1
    have ht : ‖z‖^2 ≤ t ∧ t ≤ b := hp.2
    exact ⟨⟨hz.1, ht.1.trans ht.2⟩, hz.2⟩
  have hbox (t : ℝ) :
      ν (box t) = volume (s ∩ {z : ℂ | ‖z‖^2 ≤ t}) * k := by
    dsimp only [ν, box, k]
    rw [Measure.prod_prod, smul_apply, smul_eq_mul, Real.volume_Ioc]
  rw [hm, ← hbox a, ← hbox b]
  exact ⟨measure_mono hlo, measure_mono hhi⟩

-- At positive shell thickness the upper disk bound already has constant one.
-- The inner disk loses no area, and the same shell can be used in rotated charts.
theorem fourFacet_finite_shell_certificate (a b : ℝ) (hab : a < b) :
    let V := (volume : Measure ℂ).prod (volume : Measure ℂ)
    let H := fun p : ℂ × ℂ => ‖p.1‖^2 + ‖p.2‖^2
    let κ := (volume : Measure ℂ) (Metric.closedBall 0 1)
    let k := κ * ENNReal.ofReal (b-a)
    let E := H ⁻¹' Ioc a b
    let η := k⁻¹ • V.restrict E
    IsFiniteMeasure η ∧
      volume.restrict {z : ℂ | ‖z‖^2 ≤ a} ≤ Measure.map Prod.fst η ∧
      Measure.map Prod.fst η ≤ volume.restrict {z : ℂ | ‖z‖^2 ≤ b} ∧
      ∀ T : ℂ × ℂ → ℂ × ℂ, MeasurePreserving T V V →
        (∀ p, H (T p) = H p) → MeasurePreserving T η η := by
  intro V H κ k E η
  have hκ : κ < ⊤ := (isCompact_closedBall (0 : ℂ) 1).measure_lt_top
  have hκpos : 0 < κ := by
    dsimp only [κ]
    rw [Complex.volume_closedBall]
    positivity
  have hkpos : 0 < k := mul_pos hκpos (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
  have hkfin : k < ⊤ := ENNReal.mul_lt_top hκ ENNReal.ofReal_lt_top
  have cancel (x : ℝ≥0∞) : k⁻¹ * (x * k) = x := by
    rw [mul_left_comm, ENNReal.inv_mul_cancel hkpos.ne' hkfin.ne, mul_one]
  have hbounds (s : Set ℂ) (hs : MeasurableSet s) :
      volume (s ∩ {z : ℂ | ‖z‖^2 ≤ a}) ≤ Measure.map Prod.fst η s ∧
      Measure.map Prod.fst η s ≤ volume (s ∩ {z : ℂ | ‖z‖^2 ≤ b}) := by
    let M := V ((Prod.fst ⁻¹' s) ∩ E)
    have h : volume (s ∩ {z : ℂ | ‖z‖^2 ≤ a}) * k ≤ M ∧
        M ≤ volume (s ∩ {z : ℂ | ‖z‖^2 ≤ b}) * k :=
      fourFacet_shell_disk_bounds a b s hs
    have hm : Measure.map Prod.fst η s = k⁻¹ * M := by
      rw [Measure.map_apply measurable_fst hs]
      change (k⁻¹ • V.restrict E) (Prod.fst ⁻¹' s) = _
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply (hs.preimage measurable_fst)]
    rw [hm]
    exact ⟨by simpa only [cancel] using mul_le_mul_left' h.1 k⁻¹,
      by simpa only [cancel] using mul_le_mul_left' h.2 k⁻¹⟩
  refine ⟨⟨?_⟩, Measure.le_iff.mpr ?_, Measure.le_iff.mpr ?_, ?_⟩
  · have h := (hbounds univ MeasurableSet.univ).2
    rw [Measure.map_apply measurable_fst MeasurableSet.univ] at h
    simp only [Set.preimage_univ, Set.univ_inter] at h
    have hsub : {z : ℂ | ‖z‖^2 ≤ b} ⊆ Metric.closedBall 0 (|b|+1) := by
      intro z hz
      change ‖z‖^2 ≤ b at hz
      rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith only [hz, sq_nonneg (‖z‖-1), le_abs_self b, abs_nonneg b]
    exact (h.trans (measure_mono hsub)).trans_lt
      (isCompact_closedBall (0 : ℂ) (|b|+1)).measure_lt_top
  · intro s hs
    rw [Measure.restrict_apply hs]
    exact (hbounds s hs).1
  · intro s hs
    rw [Measure.restrict_apply hs]
    exact (hbounds s hs).2
  · intro T hT hrot
    have hH : Measurable H := by dsimp only [H]; fun_prop
    have hE : MeasurableSet E := measurableSet_Ioc.preimage hH
    refine ⟨hT.measurable, ?_⟩
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply hT.measurable hs]
    change (k⁻¹ • V.restrict E) (T ⁻¹' s) = (k⁻¹ • V.restrict E) s
    rw [smul_apply, smul_apply, Measure.restrict_apply (hs.preimage hT.measurable),
      Measure.restrict_apply hs]
    have he : T ⁻¹' s ∩ E = T ⁻¹' (s ∩ E) := by
      ext p
      change (T p ∈ s ∧ H p ∈ Ioc a b) ↔ T p ∈ s ∧ H (T p) ∈ Ioc a b
      rw [hrot]
    rw [he, ← Measure.map_apply hT.measurable (hs.inter hE), hT.map_eq]
```
