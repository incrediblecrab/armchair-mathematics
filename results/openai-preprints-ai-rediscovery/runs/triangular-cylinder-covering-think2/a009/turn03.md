```lean
theorem polarSlab_fourBall_lift_price
    {E : Type*} [MeasurableSpace E] (ν : Measure E) [SFinite ν]
    (r : E → ℝ) (hr : Measurable r)
    (hdisk : Measure.map r ν = volume.restrict (Ici 0))
    {K : Set Space} {m : ℕ} {c : Fin m → Cylinder} (hc : Covers K c)
    (L : E × E → Space)
    (hK : ∀ p : E × E, r p.1 + r p.2 ≤ 1 → L p ∈ K)
    (U : Fin m → E × E → E × E)
    (hU : ∀ i, MeasurePreserving (U i) (ν.prod ν) (ν.prod ν))
    (hrad : ∀ i p, r (U i p).1 + r (U i p).2 = r p.1 + r p.2)
    (g : Fin m → E → Space) (hg : ∀ i, Measurable (g i))
    (hproj : ∀ i p, r p.1 + r p.2 ≤ 1 →
      projection (c i).axis (L p) = g i (U i p).1)
    (A : ℝ) (hA : 0 < A)
    (hprice : ∀ i, ν (g i ⁻¹' (c i).base) ≤
      ENNReal.ofReal (area (c i).base / A)) :
    A ≤ totalArea c := by
  classical
  have interval_le (a b : ℝ) :
      ν (r ⁻¹' Ioc a b) ≤ ENNReal.ofReal (b-a) := by
    rw [← Measure.map_apply hr measurableSet_Ioc, hdisk,
      Measure.restrict_apply measurableSet_Ioc, ← Real.volume_Ioc]
    exact measure_mono inter_subset_left
  have interval_eq (a b : ℝ) (ha : 0 ≤ a) :
      ν (r ⁻¹' Ioc a b) = ENNReal.ofReal (b-a) := by
    have hsub : Ioc a b ⊆ Ici 0 := fun _ hx => ha.trans hx.1.le
    rw [← Measure.map_apply hr measurableSet_Ioc, hdisk,
      Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub, Real.volume_Ioc]
  let C := totalArea c / A
  have hC : 0 ≤ C :=
    div_nonneg (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) hA.le
  by_contra! hsmall
  have hC₁ : C < 1 := (div_lt_one hA).mpr hsmall
  let t := (1-C)/2
  have ht : 0 < t := by dsimp only [t]; linarith
  have hgap : C < 1-t := by dsimp only [t]; linarith
  let R (p : E × E) := r p.1 + r p.2
  have hR : Measurable R := (hr.comp measurable_fst).add (hr.comp measurable_snd)
  let S := R ⁻¹' Ioc (1-t) 1
  have hS : MeasurableSet S := hR measurableSet_Ioc
  let D := r ⁻¹' Ioc 0 (1-t)
  have hD : MeasurableSet D := hr measurableSet_Ioc
  have hνD : ν D = ENNReal.ofReal (1-t) := by
    simpa only [D, sub_zero] using interval_eq 0 (1-t) le_rfl
  have section_eq (x : E) :
      Prod.mk x ⁻¹' S = r ⁻¹' Ioc (1-t-r x) (1-r x) := by
    ext y
    change (1-t < r x + r y ∧ r x + r y ≤ 1) ↔
      (1-t-r x < r y ∧ r y ≤ 1-r x)
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  have section_cap (x : E) :
      ν (Prod.mk x ⁻¹' S) ≤ ENNReal.ofReal t := by
    rw [section_eq]
    simpa only [show (1-r x)-(1-t-r x) = t by ring] using
      interval_le (1-t-r x) (1-r x)
  have section_full (x : E) (hx : x ∈ D) :
      ν (Prod.mk x ⁻¹' S) = ENNReal.ofReal t := by
    have hh : r x ≤ 1-t := hx.2
    rw [section_eq, interval_eq _ _ (sub_nonneg.mpr hh)]
    congr 1
    ring
  have reserve : ENNReal.ofReal t * ENNReal.ofReal (1-t) ≤ (ν.prod ν) S := by
    rw [Measure.prod_apply hS]
    calc
      _ = ∫⁻ x, D.indicator (fun _ => ENNReal.ofReal t) x ∂ν := by
        simp [lintegral_indicator hD, hνD]
      _ ≤ _ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ D
        · rw [indicator_of_mem hx]
          exact (section_full x hx).symm.le
        · simp [indicator_of_notMem hx]
  let B (i : Fin m) := g i ⁻¹' (c i).base
  have hB (i : Fin m) : MeasurableSet (B i) := hg i (c i).measurable
  let W (i : Fin m) : Set (E × E) := (Prod.fst ⁻¹' B i) ∩ S
  have hW (i : Fin m) : MeasurableSet (W i) := (measurable_fst (hB i)).inter hS
  have strip_cap (i : Fin m) :
      (ν.prod ν) (W i) ≤ ENNReal.ofReal t * ν (B i) := by
    rw [Measure.prod_apply (hW i)]
    calc
      _ ≤ ∫⁻ x, (B i).indicator (fun _ => ENNReal.ofReal t) x ∂ν := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ B i
        · rw [indicator_of_mem hx]
          have hsub : Prod.mk x ⁻¹' W i ⊆ Prod.mk x ⁻¹' S := fun _ hy => hy.2
          exact (measure_mono hsub).trans (section_cap x)
        · have hempty : Prod.mk x ⁻¹' W i = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun _ hy => hx hy.1
          simp [hempty, hx]
      _ = _ := by simp [lintegral_indicator (hB i)]
  have cover_shell : S ⊆ ⋃ i, U i ⁻¹' W i := by
    intro p hp
    have hp' : 1-t < R p ∧ R p ≤ 1 := hp
    obtain ⟨i, hi⟩ := hc (L p) (hK p hp'.2)
    rw [quarterGrid_carrier_eq_preimage] at hi
    have hbase : projection (c i).axis (L p) ∈ (c i).base := hi
    rw [hproj i p hp'.2] at hbase
    apply mem_iUnion.mpr
    refine ⟨i, hbase, ?_⟩
    change R (U i p) ∈ Ioc (1-t) 1
    rwa [show R (U i p) = R p from hrad i p]
  have H : ENNReal.ofReal t * ENNReal.ofReal (1-t) ≤
      ENNReal.ofReal t * ENNReal.ofReal C := by
    calc
      _ ≤ (ν.prod ν) S := reserve
      _ ≤ (ν.prod ν) (⋃ i, U i ⁻¹' W i) := measure_mono cover_shell
      _ ≤ ∑ i, (ν.prod ν) (U i ⁻¹' W i) := by
        simpa only [tsum_fintype] using
          (measure_iUnion_le (μ := ν.prod ν) fun i => U i ⁻¹' W i)
      _ ≤ ∑ i, ENNReal.ofReal t * ENNReal.ofReal (area (c i).base / A) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Measure.map_apply (hU i).measurable (hW i), (hU i).map_eq]
        apply (strip_cap i).trans
        gcongr <;> exact hprice i
      _ = _ := by
        have hnn (i : Fin m) (_ : i ∈ (Finset.univ : Finset (Fin m))) :
            0 ≤ area (c i).base / A := div_nonneg ENNReal.toReal_nonneg hA.le
        simp only [C, totalArea, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg hnn,
          Finset.mul_sum]
  simp only [← ENNReal.ofReal_mul ht.le] at H
  have hreal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).2 H
  rw [ENNReal.toReal_ofReal (mul_nonneg ht.le (hC.trans hgap.le)),
    ENNReal.toReal_ofReal (mul_nonneg ht.le hC)] at hreal
  exact (not_le_of_gt (mul_lt_mul_of_pos_left hgap ht)) hreal

/-- An orthonormal planar chart uses exactly the ambient area in `Problem.area`,
without a direction-dependent normalization. -/
theorem polarSlab_plane_chart_area
    (f : EuclideanSpace ℝ (Fin 2) → Space) (hf : Isometry f)
    (s : Set (EuclideanSpace ℝ (Fin 2))) :
    Measure.euclideanHausdorffMeasure 2 (f '' s) = volume s := by
  calc
    _ = Measure.euclideanHausdorffMeasure 2 s := by
      first
      | exact hf.euclideanHausdorffMeasure_image s 2
      | exact hf.euclideanHausdorffMeasure_image 2 s
      | exact hf.euclideanHausdorffMeasure_image s
      | have h (d : ℝ) : Measure.hausdorffMeasure d (f '' s) =
            Measure.hausdorffMeasure d s := by
          first
          | exact hf.hausdorffMeasure_image s d
          | exact hf.hausdorffMeasure_image d s
          | exact hf.hausdorffMeasure_image s
          | exact?
        simp [Measure.euclideanHausdorffMeasure, h]
    _ = volume s := by
      have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
      have heq : (Measure.euclideanHausdorffMeasure 2 :
          Measure (EuclideanSpace ℝ (Fin 2))) = volume := by
        first
        | solve_by_elim [Measure.euclideanHausdorffMeasure_eq_volume]
        | exact?
        | have H : (Measure.euclideanHausdorffMeasure
              (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :
              Measure (EuclideanSpace ℝ (Fin 2))) = volume := by
            first | exact? | symm; exact?
          simpa only [hdim] using H
      rw [heq]
```
