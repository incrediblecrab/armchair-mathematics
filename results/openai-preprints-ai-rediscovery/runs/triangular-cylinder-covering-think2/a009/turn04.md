```lean
set_option maxHeartbeats 2000000 in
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
        | simp <;> done
        | simp [Measure.euclideanHausdorffMeasure] <;> done
        | exact?
        | symm; exact?
        | have H : (Measure.euclideanHausdorffMeasure
              (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :
              Measure (EuclideanSpace ℝ (Fin 2))) = volume := by
            first
            | simp <;> done
            | exact?
            | symm; exact?
          simpa only [hdim] using H
        | unfold Measure.euclideanHausdorffMeasure
          first
          | exact?
          | symm; exact?
          | apply? <;> simp_all <;> done
          | symm; apply? <;> simp_all <;> done
        | ext t ht
          first
          | simp [Measure.euclideanHausdorffMeasure, ht] <;> done
          | exact?
          | symm; exact?
      rw [heq]

/-- Two slab constraints bound the minimum shadow without needing measurability
of the body or of its shadow. In an adapted orthonormal chart the two normal
rows are `(a,0)` and `(b,d)`, so the area denominator is `a*d`, independent
of the shear `b`. Unit polar slabs give the upper bound `4/(a*d)`. -/
theorem polarSlab_two_rows_shadow_bound
    {K : Set Space} (u : Space) (hu : ‖u‖ = 1)
    (f : EuclideanSpace ℝ (Fin 2) → Space) (hf : Isometry f)
    (q : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (hq : MeasurePreserving q volume (volume.prod volume))
    (a b d l h L H : ℝ) (ha : 0 < a) (hd : 0 < d)
    (hlh : l ≤ h) (hLH : L ≤ H)
    (hK : ∀ z ∈ K, ∃ v, f v = projection u z ∧
      a * (q v).1 ∈ Icc l h ∧ b * (q v).1 + d * (q v).2 ∈ Icc L H) :
    minShadowArea K ≤ (h-l)*(H-L)/(a*d) := by
  let I := Icc (l/a) (h/a)
  let T : Set (ℝ × ℝ) := (Prod.fst ⁻¹' I) ∩
    ((fun p : ℝ × ℝ => b*p.1 + d*p.2) ⁻¹' Icc L H)
  have hI : MeasurableSet I := measurableSet_Icc
  have hT : MeasurableSet T :=
    (measurable_fst hI).inter
      (((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_snd)) measurableSet_Icc)
  have fiber (x : ℝ) (hx : x ∈ I) :
      Prod.mk x ⁻¹' T = Icc ((L-b*x)/d) ((H-b*x)/d) := by
    ext y
    change (x ∈ I ∧ L ≤ b*x+d*y ∧ b*x+d*y ≤ H) ↔
      (L-b*x)/d ≤ y ∧ y ≤ (H-b*x)/d
    rw [div_le_iff₀ hd, le_div_iff₀ hd, mul_comm y d]
    constructor
    · rintro ⟨_, h₁, h₂⟩
      constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      exact ⟨hx, by linarith, by linarith⟩
  have section_vol (x : ℝ) : volume (Prod.mk x ⁻¹' T) =
      I.indicator (fun _ => ENNReal.ofReal ((H-L)/d)) x := by
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx, fiber x hx, Real.volume_Icc]
      congr 1
      ring
    · have he : Prod.mk x ⁻¹' T = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ hy => hx hy.1
      simp [he, hx]
  have hvol : (volume.prod volume) T = ENNReal.ofReal ((h-l)*(H-L)/(a*d)) := by
    rw [Measure.prod_apply hT]
    calc
      _ = ∫⁻ x : ℝ, I.indicator (fun _ => ENNReal.ofReal ((H-L)/d)) x :=
        lintegral_congr section_vol
      _ = ENNReal.ofReal ((H-L)/d) * ENNReal.ofReal (h/a-l/a) := by
        simp [lintegral_indicator hI, I, Real.volume_Icc]
      _ = _ := by
        rw [← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr hLH) hd.le)]
        congr 1
        field_simp [ha.ne', hd.ne'] <;> ring
  have hsub : projection u '' K ⊆ f '' (q ⁻¹' T) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨v, hv, h₁, h₂⟩ := hK z hz
    refine ⟨v, ⟨⟨(div_le_iff₀ ha).mpr ?_, (le_div_iff₀ ha).mpr ?_⟩, h₂⟩, hv⟩
    · simpa only [mul_comm a (q v).1] using h₁.1
    · simpa only [mul_comm a (q v).1] using h₁.2
  have hcap : Measure.euclideanHausdorffMeasure 2 (projection u '' K) ≤
      ENNReal.ofReal ((h-l)*(H-L)/(a*d)) := by
    calc
      _ ≤ Measure.euclideanHausdorffMeasure 2 (f '' (q ⁻¹' T)) := measure_mono hsub
      _ = volume (q ⁻¹' T) := polarSlab_plane_chart_area f hf _
      _ = (volume.prod volume) T := by
        rw [← Measure.map_apply hq.measurable hT, hq.map_eq]
      _ = _ := hvol
  have hi : minShadowArea K ≤ shadowArea K u := by
    unfold minShadowArea
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      exact ENNReal.toReal_nonneg
    · exact ⟨u, hu, rfl⟩
  have hn := div_nonneg (mul_nonneg (sub_nonneg.mpr hlh) (sub_nonneg.mpr hLH))
    (mul_nonneg ha.le hd.le)
  exact hi.trans (by
    simpa only [shadowArea, area, ENNReal.toReal_ofReal hn] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hcap)
```
