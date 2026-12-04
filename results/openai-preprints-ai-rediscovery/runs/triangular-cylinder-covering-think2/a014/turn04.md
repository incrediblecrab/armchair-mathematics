```lean
private theorem axial_flat_area
    (j : EuclideanSpace ℝ (Fin 2) → Space) (hj : Isometry j)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    Measure.euclideanHausdorffMeasure 2 (j '' S) = volume S := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hvol :
      (Measure.euclideanHausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 2))) =
        volume := by
    rw [← hdim]
    exact EuclideanSpace.euclideanHausdorffMeasure_eq_volume _
  rw [← hvol]
  first
  | exact hj.euclideanHausdorffMeasure_image _ _
  | simp [Measure.euclideanHausdorffMeasure, hj.hausdorffMeasure_image]

theorem axial_loss_physical_of_frame
    {K : Set Space} (hK : IsCompact K) (hc : Convex ℝ K)
    {u : Space} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    {B : Set Space} (hB : MeasurableSet B)
    (j : EuclideanSpace ℝ (Fin 2) → Space) (hj : Isometry j)
    (hn : ∀ b, inner ℝ u (j b) = 0)
    (hframe : MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => j p.1 + p.2 • u)
      (volume.prod volume) volume) :
    volume ((K \ (fun z : Space => z + t • u) ⁻¹' K) ∩ (projection u ⁻¹' B)) ≤
      ENNReal.ofReal t * Measure.euclideanHausdorffMeasure 2
        (B ∩ projection u '' K) := by
  let V := EuclideanSpace ℝ (Fin 2)
  let A := B ∩ projection u '' K
  let S := (K \ (fun z : Space => z + t • u) ⁻¹' K) ∩ (projection u ⁻¹' B)
  let T (p : V × ℝ) := j p.1 + p.2 • u
  have hπ : Continuous (projection u) := by unfold projection; fun_prop
  have hshift : Continuous (fun z : Space => z + t • u) := by fun_prop
  have hS : MeasurableSet S :=
    (hK.measurableSet.diff (hshift.measurable hK.measurableSet)).inter (hπ.measurable hB)
  have hA : MeasurableSet A := hB.inter (hK.image hπ).measurableSet
  have hT : Continuous T := (hj.continuous.comp continuous_fst).add
    (continuous_snd.smul continuous_const)
  have hπT (b : V) (r : ℝ) : projection u (T (b,r)) = j b := by
    simp [T, projection, inner_add_right, real_inner_smul_right, hu, hn]
  have hprice : volume (j ⁻¹' A) ≤ Measure.euclideanHausdorffMeasure 2 A := by
    calc
      volume (j ⁻¹' A) = Measure.euclideanHausdorffMeasure 2 (j '' (j ⁻¹' A)) :=
        (axial_flat_area j hj _).symm
      _ ≤ _ := measure_mono (Set.image_preimage_subset j A)
  have hfiber (b : V) :
      volume (Prod.mk b ⁻¹' (T ⁻¹' S)) ≤
        (j ⁻¹' A).indicator (fun _ : V => ENNReal.ofReal t) b := by
    by_cases hb : b ∈ j ⁻¹' A
    · rw [Set.indicator_of_mem hb]
      let Q : Set ℝ := {r | j b + r • u ∈ K}
      have hbd : BddAbove Q := by
        have hi : Continuous (fun z : Space => inner ℝ u z) := by fun_prop
        obtain ⟨R, hR⟩ := (hK.image hi).bddAbove
        refine ⟨R, ?_⟩
        intro q hq
        have hm : inner ℝ u (j b + q • u) ∈ (fun z : Space => inner ℝ u z) '' K :=
          ⟨j b + q • u, hq, rfl⟩
        simpa [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          hu, hn] using hR hm
      have hI : Prod.mk b ⁻¹' (T ⁻¹' S) ⊆ Icc (sSup Q - t) (sSup Q) := by
        intro r hr
        have hrK : j b + r • u ∈ K := hr.1.1
        have hnot : (j b + r • u) + t • u ∉ K := hr.1.2
        have hout : j b + (r + t) • u ∉ K := by
          simpa only [add_smul, add_assoc] using hnot
        have hrs : r ∈ Q := hrK
        have hcap : sSup Q ≤ r + t := by
          refine csSup_le ⟨r, hrs⟩ ?_
          intro q hq
          by_contra! hfar
          have hd : 0 < q - r := by linarith
          let a := t / (q - r)
          have ha : 0 ≤ a := div_nonneg ht hd.le
          have ha' : a ≤ 1 := (div_le_one hd).2 (by linarith)
          have he : a * (q - r) = t := div_mul_cancel₀ _ hd.ne'
          have hcoef : (1-a)*r + a*q = r+t := by linarith only [he]
          have hqK : j b + q • u ∈ K := hq
          have hm := hc hrK hqK (sub_nonneg.mpr ha') ha
            (show (1-a)+a=1 by ring)
          have hv : (1-a) • (j b + r • u) + a • (j b + q • u) =
              j b + (r+t) • u := by
            rw [← hcoef]
            module
          exact hout (hv ▸ hm)
        exact ⟨by linarith only [hcap], le_csSup hbd hrs⟩
      calc
        volume (Prod.mk b ⁻¹' (T ⁻¹' S)) ≤ volume (Icc (sSup Q - t) (sSup Q)) :=
          measure_mono hI
        _ = ENNReal.ofReal t := by rw [Real.volume_Icc]; congr 1 <;> ring
    · have he : Prod.mk b ⁻¹' (T ⁻¹' S) = ∅ := by
        apply Set.Subset.antisymm _ (Set.empty_subset _)
        intro r hr
        have hzK : T (b,r) ∈ K := hr.1.1
        have hzB : projection u (T (b,r)) ∈ B := hr.2
        exact (hb ⟨(hπT b r) ▸ hzB, ⟨T (b,r), hzK, hπT b r⟩⟩).elim
      simp [he, hb]
  calc
    volume S = ((volume : Measure V).prod volume) (T ⁻¹' S) :=
      (hframe.measure_preimage hS.nullMeasurableSet).symm
    _ = ∫⁻ b : V, volume (Prod.mk b ⁻¹' (T ⁻¹' S)) :=
      Measure.prod_apply (hT.measurable hS)
    _ ≤ ∫⁻ b : V, (j ⁻¹' A).indicator (fun _ : V => ENNReal.ofReal t) b :=
      lintegral_mono hfiber
    _ = ENNReal.ofReal t * volume (j ⁻¹' A) := by
      rw [lintegral_indicator (hj.continuous.measurable hA)]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hprice (zero_le _)

private theorem axial_shadow_finite_of_frame
    {K : Set Space} (hK : IsCompact K) {u : Space} (hu : ‖u‖ = 1)
    (j : EuclideanSpace ℝ (Fin 2) → Space) (hj : Isometry j)
    (hn : ∀ b, inner ℝ u (j b) = 0)
    (hframe : MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => j p.1 + p.2 • u)
      (volume.prod volume) volume) :
    Measure.euclideanHausdorffMeasure 2 (projection u '' K) ≠ ⊤ := by
  let V := EuclideanSpace ℝ (Fin 2)
  let T (p : V × ℝ) := j p.1 + p.2 • u
  have hπ : Continuous (projection u) := by unfold projection; fun_prop
  have hπT (b : V) (r : ℝ) : projection u (T (b,r)) = j b := by
    simp [T, projection, inner_add_right, real_inner_smul_right, hu, hn]
  have hd : Continuous (fun y : Space => dist y (j 0)) := continuous_id.dist continuous_const
  obtain ⟨R, hR⟩ := ((hK.image hπ).image hd).bddAbove
  let C := j '' Metric.closedBall (0 : V) (R+1)
  have hC : IsCompact C := (isCompact_closedBall (0 : V) (R+1)).image hj.continuous
  let U := Metric.ball (j 0) (R+1) \ C
  have hU : IsOpen U := Metric.isOpen_ball.inter hC.isClosed.isOpen_compl
  have hnot (b : V) : j b ∉ U := by
    rintro ⟨hb, hnC⟩
    apply hnC
    refine ⟨b, Metric.mem_closedBall.mpr ?_, rfl⟩
    rw [← hj.dist_eq b 0]
    exact (Metric.mem_ball.mp hb).le
  have hsub : projection u '' K ⊆ C := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hbad
    let O := projection u ⁻¹' U
    have hO : IsOpen O := hU.preimage hπ
    have hp : O.Nonempty := by
      refine ⟨z, ?_, hbad⟩
      apply Metric.mem_ball.mpr
      have hh : dist (projection u z) (j 0) ≤ R :=
        hR ⟨projection u z, ⟨z, hz, rfl⟩, rfl⟩
      linarith
    have he : T ⁻¹' O = ∅ := by
      apply Set.Subset.antisymm _ (Set.empty_subset _)
      rintro ⟨b,r⟩ hr
      change projection u (T (b,r)) ∈ U at hr
      rw [hπT] at hr
      exact (hnot b hr).elim
    have hzero : volume O = 0 := by
      calc
        volume O = ((volume : Measure V).prod volume) (T ⁻¹' O) :=
          (hframe.measure_preimage hO.measurableSet.nullMeasurableSet).symm
        _ = 0 := by rw [he, measure_empty]
    exact (hO.measure_pos volume hp).ne' hzero
  apply ne_of_lt
  calc
    Measure.euclideanHausdorffMeasure 2 (projection u '' K) ≤
        Measure.euclideanHausdorffMeasure 2 C := measure_mono hsub
    _ = volume (Metric.closedBall (0 : V) (R+1)) := axial_flat_area j hj _
    _ < ⊤ := by
      first
      | exact (isCompact_closedBall (0 : V) (R+1)).measure_lt_top
      | exact (isCompact_closedBall (0 : V) (R+1)).measure_lt_top volume
      | exact?

theorem axial_cubic_loss_counterexample
    {K : Set Space} (hK : IsConvexBody K) {V D : ℝ} (hV : 0 < V) (hD : 0 < D)
    (frames : ∀ u : Space, ‖u‖ = 1 →
      ∃ j : EuclideanSpace ℝ (Fin 2) → Space, Isometry j ∧
        (∀ b, inner ℝ u (j b) = 0) ∧
        MeasurePreserving
          (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => j p.1 + p.2 • u)
          (volume.prod volume) volume)
    (loss : ∀ u : Space, ‖u‖ = 1 → ∀ s : ℝ, 0 < s → s ≤ 1 →
      ENNReal.ofReal (V * (1 - (1-s)^3)) ≤
        volume (K \ (fun z : Space => z + (s*D) • u) ⁻¹' K))
    {m : ℕ} (c : Fin m → Cylinder) (hcover : Covers K c)
    (hcheap : totalArea c < (3*V/D)/2) : ¬ P := by
  obtain ⟨x,hx⟩ := hK.2.2
  obtain ⟨i,_⟩ := hcover x (interior_subset hx)
  have hmin : 3*V/D ≤ minShadowArea K := by
    unfold minShadowArea
    refine le_csInf ⟨shadowArea K (c i).axis, (c i).axis, (c i).unit_axis, rfl⟩ ?_
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨j,hj,hn,hF⟩ := frames u hu
    have hfinite := axial_shadow_finite_of_frame hK.1 hu j hj hn hF
    have harea : ENNReal.ofReal (shadowArea K u) =
        Measure.euclideanHausdorffMeasure 2 (projection u '' K) :=
      ENNReal.ofReal_toReal hfinite
    have ha : 0 ≤ shadowArea K u := ENNReal.toReal_nonneg
    apply (div_le_iff₀ hD).mpr
    by_contra! hbad
    let s := (3*V - shadowArea K u * D)/(6*V)
    have h6 : 0 < 6*V := by positivity
    have hs : 0 < s := div_pos (sub_pos.mpr hbad) h6
    have hs1 : s ≤ 1 := (div_le_one h6).2 (by linarith [mul_nonneg ha hD.le])
    have heq : s*(6*V) = 3*V - shadowArea K u * D := div_mul_cancel₀ _ h6.ne'
    have hsd := mul_nonneg hs.le hD.le
    have hbound : volume (K \ (fun z : Space => z + (s*D) • u) ⁻¹' K) ≤
        ENNReal.ofReal (s*D) * Measure.euclideanHausdorffMeasure 2 (projection u '' K) := by
      simpa only [Set.preimage_univ, Set.inter_univ, Set.univ_inter] using
        (axial_loss_physical_of_frame hK.1 hK.2.1 hu hsd
          (B := Set.univ) MeasurableSet.univ j hj hn hF)
    have hh : ENNReal.ofReal (V * (1-(1-s)^3)) ≤
        ENNReal.ofReal ((s*D)*shadowArea K u) := by
      rw [ENNReal.ofReal_mul hsd, harea]
      exact (loss u hu s hs hs1).trans hbound
    have hraw : V * (1-(1-s)^3) ≤ (s*D)*shadowArea K u := by
      have htgt := mul_nonneg hsd ha
      first
      | exact (ENNReal.ofReal_le_ofReal_iff htgt).mp hh
      | by_cases hp : 0 ≤ V * (1-(1-s)^3)
        · have H := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
          simpa only [ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal htgt] using H
        · exact (lt_of_not_ge hp).le.trans htgt
    have hlin : V*(3-3*s+s^2) ≤ D*shadowArea K u := by
      by_contra! hlt
      have H := mul_lt_mul_of_pos_left hlt hs
      nlinarith only [H,hraw]
    nlinarith only [hbad,heq,hlin,mul_nonneg hV.le (sq_nonneg s)]
  intro hP
  have H := hP K hK m c hcover
  linarith only [H,hmin,hcheap]
```
