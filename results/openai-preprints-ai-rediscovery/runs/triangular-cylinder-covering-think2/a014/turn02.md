```lean
set_option maxHeartbeats 1500000 in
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
  let ν : Measure Space := Measure.euclideanHausdorffMeasure 2
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hvol :
      (Measure.euclideanHausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 2))) =
        volume := by
    rw [← hdim]
    exact?
  have hdom : Measure.map j (volume : Measure V) ≤ ν := by
    refine Measure.le_iff.mpr ?_
    intro s hs
    rw [Measure.map_apply hj.continuous.measurable hs]
    calc
      volume (j ⁻¹' s) = Measure.euclideanHausdorffMeasure 2 (j ⁻¹' s) := by rw [hvol]
      _ = Measure.euclideanHausdorffMeasure 2 (j '' (j ⁻¹' s)) := by
        symm
        first
        | exact hj.euclideanHausdorffMeasure_image _ _
        | simp [Measure.euclideanHausdorffMeasure, hj.hausdorffMeasure_image]
        | exact?
      _ ≤ ν s := measure_mono (Set.image_preimage_subset j s)
  let S := (K \ (fun z : Space => z + t • u) ⁻¹' K) ∩ (projection u ⁻¹' B)
  let F (z : Space) := (projection u z, inner ℝ u z)
  let G (p : Space × ℝ) := p.1 + p.2 • u
  let T (p : V × ℝ) := j p.1 + p.2 • u
  have hπ : Continuous (projection u) := by unfold projection; fun_prop
  have hshift : Continuous (fun z : Space => z + t • u) := by fun_prop
  have hS : MeasurableSet S :=
    (hK.measurableSet.diff (hshift.measurable hK.measurableSet)).inter (hπ.measurable hB)
  have heval (b : Space) (r : ℝ) (hb : inner ℝ u b = 0) :
      F (b + r • u) = (b, r) := by
    simp [F, projection, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, hb]
  have hE : MeasurableSet (F '' S) := by
    have he : F '' S =
        (fun p : Space × ℝ => inner ℝ u p.1) ⁻¹' {0} ∩ G ⁻¹' S := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨?_, ?_⟩
        · change inner ℝ u (projection u z) = 0
          simp [projection, inner_sub_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq, hu]
        · change z - (inner ℝ u z) • u + (inner ℝ u z) • u ∈ S
          rwa [sub_add_cancel]
      · rintro ⟨hp, hs⟩
        exact ⟨G p, hs, (heval p.1 p.2 hp).trans (Prod.eta p)⟩
    rw [he]
    have hm : Continuous (fun p : Space × ℝ => inner ℝ u p.1) := by fun_prop
    have hg : Continuous G := by dsimp [G]; fun_prop
    exact (hm.measurable (measurableSet_singleton _)).inter (hg.measurable hS)
  let L (b : Space) := volume (Prod.mk b ⁻¹' (F '' S))
  have hL : Measurable L := by
    dsimp only [L]
    exact?
  have hT : Continuous T := hj.continuous.comp continuous_fst |>.add
    (continuous_snd.smul continuous_const)
  have hfiber (b : V) :
      Prod.mk b ⁻¹' (T ⁻¹' S) ⊆ Prod.mk (j b) ⁻¹' (F '' S) := by
    intro r hr
    exact ⟨T (b,r), hr, heval (j b) r (hn b)⟩
  calc
    volume S = ((volume : Measure V).prod volume) (T ⁻¹' S) :=
      (hframe.measure_preimage hS.nullMeasurableSet).symm
    _ = ∫⁻ b : V, volume (Prod.mk b ⁻¹' (T ⁻¹' S)) :=
      Measure.prod_apply (hT.measurable hS)
    _ ≤ ∫⁻ b : V, L (j b) := lintegral_mono fun b => measure_mono (hfiber b)
    _ = ∫⁻ b, L b ∂Measure.map j (volume : Measure V) :=
      (lintegral_map hL hj.continuous.measurable).symm
    _ ≤ ∫⁻ b, L b ∂ν := lintegral_mono' hdom fun _ => le_rfl
    _ = (ν.prod volume) (F '' S) := (Measure.prod_apply hE).symm
    _ ≤ _ := axial_loss_clipped_shadow_budget hK hc hu ht hB
```
