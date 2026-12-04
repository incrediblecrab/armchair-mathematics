```lean
open scoped ENNReal

private theorem covariogram_interval_loss
    {I : Set ℝ} (hI : Convex ℝ I) {t : ℝ} (ht : 0 ≤ t) :
    volume {x : ℝ | x ∈ I ∧ x - t ∉ I} ≤ ENNReal.ofReal t := by
  let S := {x : ℝ | x ∈ I ∧ x - t ∉ I}
  change volume S ≤ _
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  have span (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) : x - t ≤ y := by
    by_contra! hlt
    have hd : 0 < x - y := by linarith
    let a := t / (x - y)
    have ha : 0 ≤ a := div_nonneg ht hd.le
    have ha' : a ≤ 1 := (div_le_one hd).2 (by linarith)
    have hm := hI hy.1 hx.1 ha (sub_nonneg.mpr ha') (show a + (1-a) = 1 by ring)
    have he : a • y + (1-a) • x = x - t := by
      change a*y + (1-a)*x = x-t
      have hp : a*(x-y) = t := div_mul_cancel₀ _ hd.ne'
      linarith only [hp]
    exact hx.2 (he ▸ hm)
  obtain ⟨z, hz⟩ := h
  have hb : BddBelow S := ⟨z-t, fun y hy => span z hz y hy⟩
  have hs : S ⊆ Icc (sInf S) (sInf S + t) := by
    intro x hx
    have hh : x-t ≤ sInf S := le_csInf ⟨z,hz⟩ (fun y hy => span x hx y hy)
    exact ⟨csInf_le hb hx, by linarith⟩
  calc
    volume S ≤ volume (Icc (sInf S) (sInf S + t)) := measure_mono hs
    _ = _ := by rw [Real.volume_Icc]; congr 1 <;> ring

theorem covariogram_translation_chart_bound
    (K : Set Space) (hK : IsCompact K) (hc : Convex ℝ K)
    (u : Space) (hu : ‖u‖ = 1)
    (j : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] Space)
    (hj : ∀ p, inner ℝ u (j p) = 0)
    (hframe : MeasurePreserving
      (fun w : EuclideanSpace ℝ (Fin 2) × ℝ => j w.1 + w.2 • u)
      (volume.prod volume) volume)
    (t : ℝ) (ht : 0 ≤ t) :
    volume (K \ (fun z => z - t • u) ⁻¹' K) ≤
      ENNReal.ofReal t * volume (j ⁻¹' (projection u '' K)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let Φ (w : E × ℝ) : Space := j w.1 + w.2 • u
  let D := K \ (fun z => z - t • u) ⁻¹' K
  let B : Set E := j ⁻¹' (projection u '' K)
  let I (p : E) := {r : ℝ | j p + r • u ∈ K}
  have hD : MeasurableSet D :=
    hK.isClosed.measurableSet.diff
      ((continuous_id.sub continuous_const).measurable hK.isClosed.measurableSet)
  have hΦD : MeasurableSet (Φ ⁻¹' D) := hframe.measurable hD
  have hπ : Continuous (projection u) := by unfold projection; fun_prop
  have hB : MeasurableSet B :=
    j.continuous.measurable (hK.image hπ).isClosed.measurableSet
  have hproj (p : E) (r : ℝ) : projection u (j p + r • u) = j p := by
    simp [projection, inner_add_right, real_inner_smul_right, hj, hu]
  have hconv (p : E) : Convex ℝ (I p) := by
    intro x hx y hy a b ha hb hab
    have hm := hc (show j p + x • u ∈ K from hx) (show j p + y • u ∈ K from hy)
      ha hb hab
    change j p + (a*x + b*y) • u ∈ K
    have he : a • (j p + x • u) + b • (j p + y • u) =
        j p + (a*x+b*y) • u := by
      calc
        _ = (a+b) • j p + (a*x+b*y) • u := by module
        _ = _ := by rw [hab, one_smul]
    rwa [he] at hm
  have hs (p : E) : volume (Prod.mk p ⁻¹' (Φ ⁻¹' D)) ≤
      B.indicator (fun _ => ENNReal.ofReal t) p := by
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp]
      have he : Prod.mk p ⁻¹' (Φ ⁻¹' D) =
          {r : ℝ | r ∈ I p ∧ r-t ∉ I p} := by
        ext r
        change (j p + r • u ∈ K ∧ j p + r • u - t • u ∉ K) ↔
          (j p + r • u ∈ K ∧ j p + (r-t) • u ∉ K)
        rw [show j p + r • u - t • u = j p + (r-t) • u by module]
      rw [he]
      exact covariogram_interval_loss (hconv p) ht
    · rw [indicator_of_notMem hp]
      have he : Prod.mk p ⁻¹' (Φ ⁻¹' D) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        intro r hr
        exact hp ⟨j p + r • u, hr.1, hproj p r⟩
      simp [he]
  calc
    volume D = (Measure.map Φ (volume.prod volume)) D :=
      congrArg (fun μ : Measure Space => μ D) hframe.map_eq.symm
    _ = (volume.prod volume) (Φ ⁻¹' D) := Measure.map_apply hframe.measurable hD
    _ = ∫⁻ p : E, volume (Prod.mk p ⁻¹' (Φ ⁻¹' D)) := Measure.prod_apply hΦD
    _ ≤ ∫⁻ p : E, B.indicator (fun _ => ENNReal.ofReal t) p := lintegral_mono hs
    _ = ENNReal.ofReal t * volume B := by rw [lintegral_indicator hB]; simp

private theorem covariogram_plane_image
    (j : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] Space)
    (B : Set (EuclideanSpace ℝ (Fin 2))) :
    Measure.euclideanHausdorffMeasure 2 (j '' B) =
      Measure.euclideanHausdorffMeasure 2 B := by
  have hd : (0 : ℝ) ≤ 2 := by norm_num
  have hi : Measure.hausdorffMeasure 2 (j '' B) = Measure.hausdorffMeasure 2 B := by
    first
    | apply j.isometry.hausdorffMeasure_image <;> assumption
    | apply j.isometry.hausdorffMeasure_image_eq <;> assumption
    | apply le_antisymm
      · simpa using j.isometry.lipschitz.hausdorffMeasure_image_le hd B
      · first
        | simpa using j.isometry.antilipschitz.le_hausdorffMeasure_image hd B
        | let g : Space → EuclideanSpace ℝ (Fin 2) := Function.invFun (fun p => j p)
          have hg (p : EuclideanSpace ℝ (Fin 2)) : g (j p) = p :=
            Function.leftInverse_invFun j.injective p
          have hL : LipschitzOnWith 1 g (j '' B) := by
            rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩
            simp [hg, j.isometry.edist_eq]
          have he : g '' (j '' B) = B := by
            ext x
            constructor
            · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
              simpa only [hg] using hy
            · intro hx
              exact ⟨j x, ⟨x, hx, rfl⟩, hg x⟩
          simpa [he] using hL.hausdorffMeasure_image_le hd
  unfold Measure.euclideanHausdorffMeasure
  simp only [smul_apply, hi]

set_option maxHeartbeats 3000000 in
private theorem covariogram_plane_normalization :
    Measure.euclideanHausdorffMeasure 2 =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hn : Measure.euclideanHausdorffMeasure (Module.finrank ℝ E) =
      (volume : Measure E) := by
    first
    | apply Measure.euclideanHausdorffMeasure_eq_volume <;> rfl
    | apply InnerProductSpace.euclideanHausdorffMeasure_eq_volume <;> rfl
    | apply EuclideanSpace.euclideanHausdorffMeasure_eq_volume <;> rfl
    | symm; apply Measure.volume_eq_euclideanHausdorffMeasure <;> rfl
    | symm; apply InnerProductSpace.volume_eq_euclideanHausdorffMeasure <;> rfl
    | exact?
    | symm; exact?
    | unfold Measure.euclideanHausdorffMeasure
      first | exact? | symm; exact?
  simpa [E] using hn

theorem covariogram_translation_shadow_test
    (K : Set Space) (hK : IsCompact K) (hc : Convex ℝ K)
    (u : Space) (hu : ‖u‖ = 1)
    (j : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] Space)
    (hj : ∀ p, inner ℝ u (j p) = 0)
    (hframe : MeasurePreserving
      (fun w : EuclideanSpace ℝ (Fin 2) × ℝ => j w.1 + w.2 • u)
      (volume.prod volume) volume)
    (t : ℝ) (ht : 0 ≤ t) :
    volume (K \ (fun z => z - t • u) ⁻¹' K) ≤
      ENNReal.ofReal t * Measure.euclideanHausdorffMeasure 2 (projection u '' K) := by
  let B := j ⁻¹' (projection u '' K)
  have hbnd : volume B ≤ Measure.euclideanHausdorffMeasure 2 (projection u '' K) := by
    calc
      volume B = Measure.euclideanHausdorffMeasure 2 B := by
        rw [covariogram_plane_normalization]
      _ = Measure.euclideanHausdorffMeasure 2 (j '' B) := (covariogram_plane_image j B).symm
      _ ≤ _ := measure_mono (Set.image_preimage_subset _ _)
  exact (covariogram_translation_chart_bound K hK hc u hu j hj hframe t ht).trans
    (mul_le_mul_of_nonneg_left hbnd bot_le)
```
