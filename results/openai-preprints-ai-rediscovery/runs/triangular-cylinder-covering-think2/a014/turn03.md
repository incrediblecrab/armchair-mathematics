```lean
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
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hvol :
      (Measure.euclideanHausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 2))) =
        volume := by
    rw [← hdim]
    exact EuclideanSpace.euclideanHausdorffMeasure_eq_volume _
  have hprice : volume (j ⁻¹' A) ≤ Measure.euclideanHausdorffMeasure 2 A := by
    calc
      volume (j ⁻¹' A) = Measure.euclideanHausdorffMeasure 2 (j ⁻¹' A) := by rw [hvol]
      _ = Measure.euclideanHausdorffMeasure 2 (j '' (j ⁻¹' A)) := by
        symm
        first
        | exact hj.euclideanHausdorffMeasure_image _ _
        | simp [Measure.euclideanHausdorffMeasure, hj.hausdorffMeasure_image]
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
    _ ≤ _ := mul_le_mul_left' hprice _

#find MeasurePreserving (_ : EuclideanSpace ℝ (Fin 3) → (Fin 3 → ℝ)) _ _
#find MeasurePreserving (_ : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) _ _
#find MeasurePreserving (_ : (Fin 3 → ℝ) → ℝ × (Fin 2 → ℝ)) _ _
#find MeasurePreserving (_ : ℝ × (Fin 2 → ℝ) → (Fin 3 → ℝ)) _ _
#find ∃ e : Space ≃ₗᵢ[ℝ] Space, e _ = _
#find (Submodule.reflection (_ : Submodule ℝ Space)) (_ : Space) = _
```
