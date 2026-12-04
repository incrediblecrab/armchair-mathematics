```lean
open CircleCascade (X)
open scoped ENNReal

theorem stopped_material_data_of_unit_jacobian
    {v : X → ℝ → X} {Φ : X × ℝ → X} {R T : ℝ}
    (hT : 0 ≤ T) (hΦ : Continuous Φ)
    (hflow : ∀ x t, t ∈ Ioo 0 T → ‖Φ (x, t)‖ ≤ R →
      HasDerivAt (fun s => Φ (x, s)) (v (Φ (x, t)) t) t)
    (hinj : ∀ t ∈ Ioc 0 T, Function.Injective (fun x : X => Φ (x, t)))
    (hjac : ∀ t ∈ Ioc 0 T, ∀ x : X,
      (∀ s ∈ Ico 0 t, ‖Φ (x, s)‖ ≤ R) →
      DifferentiableAt ℝ (fun y : X => Φ (y, t)) x ∧
        |(fderiv ℝ (fun y : X => Φ (y, t)) x).det| = 1) :
    ∃ σ : X → ℝ, Measurable σ ∧ (∀ x, σ x ∈ Icc 0 T) ∧
      (∀ x t, t ∈ Ioo 0 (σ x) →
        HasDerivAt (fun s => Φ (x, s)) (v (Φ (x, t)) t) t) ∧
      (∀ x, σ x < T → R ≤ ‖Φ (x, σ x)‖) ∧
      (∀ t ∈ Ioc 0 T, Measure.map (fun x : X => Φ (x, t))
        (volume.restrict {x : X | t ≤ σ x}) ≤ (volume : Measure X)) := by
  classical
  let A (x : X) : Set ℝ := {s | s ∈ Icc 0 T ∧ R < ‖Φ (x, s)‖} ∪ {T}
  let σ (x : X) := sInf (A x)
  have hend (x : X) : T ∈ A x := Or.inr rfl
  have hbase (x : X) : (0 : ℝ) ∈ lowerBounds (A x) := by
    intro s hs
    rcases hs with hs | hs
    · exact hs.1.1
    · simpa only [show s = T from hs] using hT
  have lower (x : X) {s : ℝ} (hs : s ∈ A x) : σ x ≤ s :=
    csInf_le ⟨0, hbase x⟩ hs
  have bounds (x : X) : σ x ∈ Icc 0 T :=
    ⟨le_csInf ⟨T, hend x⟩ (fun _ hs => hbase x hs), lower x (hend x)⟩
  have cut_lt (x : X) (a : ℝ) : σ x < a ↔ ∃ s ∈ A x, s < a := by
    constructor
    · intro h
      by_contra! hall
      exact (not_le_of_gt h) (le_csInf ⟨T, hend x⟩ hall)
    · rintro ⟨s, hs, hsa⟩
      exact (lower x hs).trans_lt hsa
  have hopen (a : ℝ) : IsOpen (σ ⁻¹' Iio a) := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨s, hs, hsa⟩ := (cut_lt x a).1 hx
    rcases hs with hs | hs
    · have hc : Continuous (fun y : X => ‖Φ (y, s)‖) :=
        (hΦ.comp (continuous_id.prodMk continuous_const)).norm
      have hn : {y : X | R < ‖Φ (y, s)‖} ∈ nhds x :=
        (isOpen_lt continuous_const hc).mem_nhds hs.2
      apply Filter.mem_of_superset hn
      intro y hy
      exact (cut_lt y a).2 ⟨s, Or.inl ⟨hs.1, hy⟩, hsa⟩
    · have hTa : T < a := by simpa only [show s = T from hs] using hsa
      apply Filter.Eventually.of_forall
      intro y
      exact (bounds y).2.trans_lt hTa
  have hmeas : Measurable σ := by
    first
    | exact measurable_of_Iio fun a => (hopen a).measurableSet
    | exact (upperSemicontinuous_iff_isOpen_preimage.mpr hopen).measurable
  have inside (x : X) {t : ℝ} (ht : t ≤ σ x) :
      ∀ s ∈ Ico 0 t, ‖Φ (x, s)‖ ≤ R := by
    intro s hs
    apply le_of_not_gt
    intro hout
    have hm : s ∈ A x :=
      Or.inl ⟨⟨hs.1, hs.2.le.trans (ht.trans (bounds x).2)⟩, hout⟩
    exact (not_lt_of_ge (ht.trans (lower x hm))) hs.2
  have hexit (x : X) (hx : σ x < T) : R ≤ ‖Φ (x, σ x)‖ := by
    apply le_of_not_gt
    intro hsmall
    have hc : Continuous (fun s : ℝ => ‖Φ (x, s)‖) :=
      (hΦ.comp (continuous_const.prodMk continuous_id)).norm
    have hn : {s : ℝ | ‖Φ (x, s)‖ < R} ∈ nhds (σ x) :=
      (isOpen_lt hc continuous_const).mem_nhds hsmall
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hn
    have hl : σ x < min (σ x + ε) T := lt_min (by linarith) hx
    obtain ⟨s, hs, hsd⟩ := (cut_lt x _).1 hl
    have hsε : s < σ x + ε := hsd.trans_le (min_le_left _ _)
    have hball : s ∈ Metric.ball (σ x) ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (lower x hs))]
      linarith only [hsε]
    rcases hs with hs | hs
    · exact (not_lt_of_ge hs.2.le) (hb hball)
    · exact (ne_of_lt (hsd.trans_le (min_le_right _ _))) (show s = T from hs)
  refine ⟨σ, hmeas, bounds, ?_, hexit, ?_⟩
  · intro x t ht
    exact hflow x t ⟨ht.1, ht.2.trans_le (bounds x).2⟩
      (inside x (t := σ x) le_rfl t ⟨ht.1.le, ht.2⟩)
  · intro t ht
    let f : X → X := fun x => Φ (x, t)
    let S : Set X := {x | t ≤ σ x}
    have hf : Continuous f := hΦ.comp (continuous_id.prodMk continuous_const)
    have hS : MeasurableSet S := measurableSet_le measurable_const hmeas
    have hj (x : X) (hx : x ∈ S) :
        DifferentiableAt ℝ f x ∧ |(fderiv ℝ f x).det| = 1 :=
      hjac t ht x (inside x hx)
    change Measure.map f (volume.restrict S) ≤ (volume : Measure X)
    suffices H : ∀ b : Set X, MeasurableSet b →
        (Measure.map f (volume.restrict S)) b ≤ volume b by
      first
      | exact Measure.le_iff.2 H
      | intro b
        calc
          _ ≤ (Measure.map f (volume.restrict S)) (toMeasurable volume b) :=
            measure_mono (subset_toMeasurable _ _)
          _ ≤ volume (toMeasurable volume b) := H _ (measurableSet_toMeasurable _ _)
          _ = volume b := measure_toMeasurable _ _
    intro b hb
    let D : Set X := (f ⁻¹' b) ∩ S
    have hD : MeasurableSet D := (hf.measurable hb).inter hS
    have hd : ∀ x ∈ D, HasFDerivWithinAt f (fderiv ℝ f x) D x :=
      fun x hx => (hj x hx.2).1.hasFDerivAt.hasFDerivWithinAt
    have hi : InjOn f D := (hinj t ht).injOn
    have harea : volume (f '' D) =
        ∫⁻ x in D, ENNReal.ofReal |(fderiv ℝ f x).det| := by
      first
      | exact addHaar_image_eq_lintegral_abs_det_fderiv volume hD hd hi
      | apply addHaar_image_eq_lintegral_abs_det_fderiv <;> assumption
      | simpa using (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD hd hi
          (fun _ : X => (1 : ℝ≥0∞)))
      | exact?
    rw [Measure.map_apply hf.measurable hb, Measure.restrict_apply (hf.measurable hb)]
    change volume D ≤ volume b
    calc
      volume D = ∫⁻ _x in D, (1 : ℝ≥0∞) := by simp
      _ = ∫⁻ x in D, ENNReal.ofReal |(fderiv ℝ f x).det| := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) hD] with x hx
        simp [(hj x hx.2).2]
      _ = volume (f '' D) := harea.symm
      _ ≤ volume b := measure_mono (by
        rintro _ ⟨x, hx, rfl⟩
        exact hx.1)
```
