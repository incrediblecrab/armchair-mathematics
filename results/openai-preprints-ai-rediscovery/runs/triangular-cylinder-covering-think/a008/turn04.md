```lean
open scoped InnerProductSpace ENNReal

private abbrev XrayPlane := EuclideanSpace ℝ (Fin 2)

private theorem xray_cons_preserving :
    MeasurePreserving (fun p : ℝ × (Fin 2 → ℝ) => (Fin.cons p.1 p.2 : Fin 3 → ℝ))
      volume volume := by
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := by
    first
    | exact MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    | exact MeasurableEquiv.piFinSuccAbove 0 (fun _ : Fin 3 => ℝ)
  have he : MeasurePreserving e volume volume := by
    dsimp only [e]
    first
    | exact volume_preserving_piFinSuccAbove _ _
    | exact volume_preserving_piFinSuccAbove _
    | exact?
  have hi : MeasurePreserving e.symm volume volume := by
    first | exact he.symm | exact he.symm e | exact MeasurePreserving.symm e he | exact?
  have hfun : (fun p : ℝ × (Fin 2 → ℝ) => (Fin.cons p.1 p.2 : Fin 3 → ℝ)) = e.symm := by
    funext p
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · change (Fin.cons p.1 p.2 : Fin 3 → ℝ) 0 = _
      simp
    · funext i
      change (Fin.cons p.1 p.2 : Fin 3 → ℝ) ((0 : Fin 3).succAbove i) = _
      simp
  rwa [hfun]

private def xrayAssemble (p : XrayPlane × ℝ) : Space :=
  WithLp.toLp 2 (Fin.cons p.2 (fun i => p.1 i) : Fin 3 → ℝ)

private theorem xray_assemble_preserving :
    MeasurePreserving xrayAssemble volume volume := by
  have hforget (n : ℕ) : MeasurePreserving
      (fun x : EuclideanSpace ℝ (Fin n) => fun i => x i) volume volume := by
    first
    | exact EuclideanSpace.volume_preserving_measurableEquiv _
    | exact EuclideanSpace.volume_preserving_measurableEquiv _ _
    | exact?
  let e : Space ≃ᵐ (Fin 3 → ℝ) := by
    first
    | exact EuclideanSpace.measurableEquiv (Fin 3)
    | exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.toMeasurableEquiv
    | exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume := hforget 3
  have hi : MeasurePreserving e.symm volume volume := by
    first | exact he.symm | exact he.symm e | exact MeasurePreserving.symm e he | exact?
  have hprod : MeasurePreserving
      (Prod.map (fun x : XrayPlane => fun i => x i) (id : ℝ → ℝ)) volume volume := by
    first
    | exact (hforget 2).prod (MeasurePreserving.id volume)
    | exact (hforget 2).prodMap (MeasurePreserving.id volume)
    | exact?
  have hswap : MeasurePreserving (Prod.swap : (Fin 2 → ℝ) × ℝ → _) volume volume := by
    first | exact measurePreserving_swap | exact measurePreserving_swap _ _ | exact?
  exact hi.comp (xray_cons_preserving.comp (hswap.comp hprod))

private theorem xray_coord_sq (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i, (x i)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp [PiLp.inner_apply, Real.inner_apply, pow_two]

theorem orthogonal_fiber_volume_frame (u : Space) (hu : ‖u‖ = 1) :
    ∃ j : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] Space,
      (∀ y, inner ℝ u (j y) = 0) ∧
      (∀ B : Set (EuclideanSpace ℝ (Fin 2)),
        Measure.euclideanHausdorffMeasure 2 (j '' B) = volume B) ∧
      MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => j p.1 + p.2 • u)
        volume volume := by
  let N := (ℝ ∙ u)ᗮ
  have hm (z : Space) : z ∈ N ↔ inner ℝ u z = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right
  have hu₀ : u ≠ 0 := by rintro rfl; simp at hu
  have hl : Module.finrank ℝ (ℝ ∙ u) = 1 := finrank_span_singleton hu₀
  have hs := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
  have hspace : Module.finrank ℝ Space = 3 := by simp [Space]
  have hn : Module.finrank ℝ N = 2 := by
    change Module.finrank ℝ (ℝ ∙ u)ᗮ = 2
    omega
  obtain ⟨e⟩ : Nonempty (N ≃ₗᵢ[ℝ] XrayPlane) := by
    change Nonempty (N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    rw [← hn]
    exact ⟨(stdOrthonormalBasis ℝ N).repr⟩
  let j : XrayPlane →ₗᵢ[ℝ] Space :=
    { toLinearMap := N.subtype.comp e.symm.toLinearEquiv.toLinearMap
      norm_map' := fun y => e.symm.norm_map y }
  have hort (y : XrayPlane) : inner ℝ u (j y) = 0 := (hm _).mp (e.symm y).property
  have harea (B : Set XrayPlane) : Measure.euclideanHausdorffMeasure 2 (j '' B) = volume B := by
    calc
      _ = Measure.euclideanHausdorffMeasure 2 B := j.isometry.euclideanHausdorffMeasure_image _
      _ = _ := by
        have h₂ : Module.finrank ℝ XrayPlane = 2 := by simp [XrayPlane]
        have hv : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ XrayPlane) :
            Measure XrayPlane) = volume := InnerProductSpace.euclideanHausdorffMeasure_eq_volume
        rw [h₂] at hv
        rw [hv]
  let T : Space →ₗ[ℝ] XrayPlane :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin 2 => x i.succ)
      map_add' := by intro x y; ext i; rfl
      map_smul' := by intro a x; ext i; rfl }
  let A : Space →ₗᵢ[ℝ] Space :=
    { toLinearMap :=
        { toFun := fun x => j (T x) + (x 0) • u
          map_add' := by
            intro x y
            simp only [map_add]
            change j (T x) + j (T y) + (x 0 + y 0) • u = _
            rw [add_smul]
            abel
          map_smul' := by
            intro a x
            simp only [map_smul]
            change a • j (T x) + (a * x 0) • u = a • (j (T x) + (x 0) • u)
            rw [smul_add, smul_smul] }
      norm_map' := by
        intro x
        change ‖j (T x) + (x 0) • u‖ = ‖x‖
        have hi : inner ℝ (j (T x)) ((x 0) • u) = 0 := by
          rw [real_inner_smul_right, real_inner_comm _ u, hort, mul_zero]
        have ht : ‖T x‖^2 = ∑ i : Fin 2, (x i.succ)^2 := xray_coord_sq 2 _
        have hx : ‖x‖^2 = (x 0)^2 + ∑ i : Fin 2, (x i.succ)^2 := by
          rw [xray_coord_sq, Fin.sum_univ_succ]
        have heq : ‖j (T x) + (x 0) • u‖^2 = ‖x‖^2 := by
          rw [norm_add_sq_real, hi, j.norm_map, norm_smul, hu, mul_one, Real.norm_eq_abs,
            sq_abs, ht, hx]
          ring
        first
        | exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq
        | nlinarith only [heq, norm_nonneg (j (T x) + (x 0) • u), norm_nonneg x] }
  have hval (p : XrayPlane × ℝ) : A (xrayAssemble p) = j p.1 + p.2 • u := by
    have ht : T (xrayAssemble p) = p.1 := by
      ext i
      change (Fin.cons p.2 (fun k => p.1 k) : Fin 3 → ℝ) i.succ = _
      simp
    change j (T (xrayAssemble p)) + ((Fin.cons p.2 (fun k => p.1 k) : Fin 3 → ℝ) 0) • u = _
    simp [ht]
  have hsurj : Function.Surjective A := by
    intro x
    let w : N := ⟨projection u x, (hm _).mpr (by
      simp [projection, inner_sub_right, real_inner_smul_right, hu])⟩
    refine ⟨xrayAssemble (e w, inner ℝ u x), ?_⟩
    rw [hval]
    change ((e.symm (e w) : N) : Space) + (inner ℝ u x) • u = x
    rw [e.symm_apply_apply]
    exact sub_add_cancel _ _
  have hA : MeasurePreserving A volume volume := by
    first
    | exact (LinearIsometryEquiv.ofSurjective A hsurj).measurePreserving
    | refine ⟨A.continuous.measurable, Measure.ext fun B hB => ?_⟩
      rw [Measure.map_apply A.continuous.measurable hB]
      have hv : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ Space) :
          Measure Space) = volume := InnerProductSpace.euclideanHausdorffMeasure_eq_volume
      rw [← hv]
      have hi : A '' (A ⁻¹' B) = B := by
        apply Set.Subset.antisymm (Set.image_preimage_subset _ _)
        intro b hb
        obtain ⟨a, rfl⟩ := hsurj b
        exact ⟨a, hb, rfl⟩
      calc
        _ = Measure.euclideanHausdorffMeasure (Module.finrank ℝ Space) (A '' (A ⁻¹' B)) :=
          (A.isometry.euclideanHausdorffMeasure_image _).symm
        _ = _ := by rw [hi]
  refine ⟨j, hort, harea, ?_⟩
  have heq : A ∘ xrayAssemble = fun p : XrayPlane × ℝ => j p.1 + p.2 • u := funext hval
  simpa only [heq] using hA.comp xray_assemble_preserving

theorem xray_price_on_covering_fibers {K : Set Space} {m : ℕ} {c : Fin m → Cylinder}
    (hc : Covers K c) (f : Space → ℝ≥0∞) (hf : Measurable f)
    (hline : ∀ i, ∀ b ∈ (c i).base, (∫⁻ t : ℝ, f (b + t • (c i).axis)) ≤ 1) :
    (volume.withDensity f) K ≤ ENNReal.ofReal (totalArea c) := by
  classical
  have hsingle (i : Fin m) :
      (volume.withDensity f) (c i).carrier ≤ Measure.euclideanHausdorffMeasure 2 (c i).base := by
    let d := c i
    obtain ⟨j, hort, harea, hφ⟩ := orthogonal_fiber_volume_frame d.axis d.unit_axis
    let φ := fun p : XrayPlane × ℝ => j p.1 + p.2 • d.axis
    let B := j ⁻¹' d.base
    have hB : MeasurableSet B := d.measurable.preimage j.continuous.measurable
    have hd : MeasurableSet d.carrier := by
      rw [quarterGrid_carrier_eq_preimage]
      apply d.measurable.preimage
      unfold projection
      fun_prop
    have hmem (y : XrayPlane) (t : ℝ) : φ (y,t) ∈ d.carrier ↔ y ∈ B := by
      rw [quarterGrid_carrier_eq_preimage]
      change projection d.axis (j y + t • d.axis) ∈ d.base ↔ j y ∈ d.base
      simp [projection, inner_add_right, real_inner_smul_right, hort, d.unit_axis,
        real_inner_self_eq_norm_sq]
    let g := d.carrier.indicator f
    have hg : Measurable g := hf.indicator hd
    have hp : MeasurePreserving φ volume volume := hφ
    have hcomp : (∫⁻ p : XrayPlane × ℝ, g (φ p)) = ∫⁻ z, g z := by
      first
      | exact hp.lintegral_comp hg
      | exact hp.lintegral_comp hg.aemeasurable
      | rw [← hp.map_eq]; exact (lintegral_map hg hp.measurable).symm
    change (volume.withDensity f) d.carrier ≤ Measure.euclideanHausdorffMeasure 2 d.base
    calc
      _ = ∫⁻ z, g z := by rw [withDensity_apply _ hd, ← lintegral_indicator hd]
      _ = ∫⁻ p : XrayPlane × ℝ, g (φ p) := hcomp.symm
      _ = ∫⁻ y : XrayPlane, ∫⁻ t : ℝ, g (φ (y,t)) := by
        first
        | exact lintegral_prod _ (hg.comp hp.measurable).aemeasurable
        | exact lintegral_prod _ (hg.comp hp.measurable)
        | exact?
      _ ≤ ∫⁻ y : XrayPlane, B.indicator (fun _ => (1 : ℝ≥0∞)) y := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ B
        · rw [Set.indicator_of_mem hy]
          have he (t : ℝ) : g (φ (y,t)) = f (j y + t • d.axis) :=
            Set.indicator_of_mem ((hmem y t).mpr hy) _
          simp only [he]
          exact hline i (j y) hy
        · have he (t : ℝ) : g (φ (y,t)) = 0 :=
            Set.indicator_of_notMem (fun h => hy ((hmem y t).mp h)) _
          simp [he, hy]
      _ = volume B := by rw [lintegral_indicator hB]; simp
      _ ≤ _ := by rw [← harea]; exact measure_mono (Set.image_preimage_subset _ _)
  calc
    _ ≤ (volume.withDensity f) (⋃ i, (c i).carrier) :=
      measure_mono (fun z hz => Set.mem_iUnion.mpr (hc z hz))
    _ ≤ ∑ i, (volume.withDensity f) (c i).carrier := by
      simpa only [tsum_fintype] using
        (measure_iUnion_le (μ := volume.withDensity f) (fun i => (c i).carrier))
    _ ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base :=
      Finset.sum_le_sum fun i _ => hsingle i
    _ = _ := by
      unfold totalArea
      rw [ENNReal.ofReal_sum_of_nonneg]
      · exact Finset.sum_congr rfl fun i _ =>
          (ENNReal.ofReal_toReal (c i).finite_area).symm
      · exact fun i _ => ENNReal.toReal_nonneg
```
