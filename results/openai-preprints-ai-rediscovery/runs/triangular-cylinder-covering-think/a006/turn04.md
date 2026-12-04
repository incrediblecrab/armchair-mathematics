```lean
open scoped ENNReal

private theorem xray_rotate_axis (v u : Space) (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) :
    ∃ R : Space ≃ₗᵢ[ℝ] Space, R v = u := by
  classical
  let w := v - u
  by_cases hw : w = 0
  · exact ⟨LinearIsometryEquiv.refl ℝ Space, sub_eq_zero.mp hw⟩
  have hs : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) 2
  let a (x : Space) := 2 * inner ℝ w x / ‖w‖ ^ 2
  have ha (x : Space) : a x * ‖w‖ ^ 2 = 2 * inner ℝ w x :=
    div_mul_cancel₀ _ hs.ne'
  let L : Space →ₗ[ℝ] Space :=
    { toFun := fun x => x - a x • w
      map_add' := by
        intro x y
        have h : a (x + y) = a x + a y := by
          simp only [a, inner_add_right]
          ring
        rw [h, add_smul]
        abel
      map_smul' := by
        intro r x
        have h : a (r • x) = r * a x := by
          simp only [a, real_inner_smul_right]
          ring
        change r • x - a (r • x) • w = r • (x - a x • w)
        calc
          _ = r • x - (r * a x) • w := by rw [h]
          _ = r • x - r • (a x • w) := by rw [smul_smul]
          _ = _ := (smul_sub r x (a x • w)).symm }
  have hnorm (x : Space) : ‖L x‖ = ‖x‖ := by
    change ‖x - a x • w‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hh : inner ℝ x w = inner ℝ w x := real_inner_comm _ _
    rw [norm_sub_sq_real, real_inner_smul_right, hh, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    linear_combination a x * (ha x)
  let I : Space →ₗᵢ[ℝ] Space := ⟨L, hnorm⟩
  have hsur : Function.Surjective I := by
    change Function.Surjective L
    first
    | exact (FiniteDimensional.injective_iff_surjective L).mp I.injective
    | have hneg (x : Space) : a (L x) = -a x := by
        change 2 * inner ℝ w (x - a x • w) / ‖w‖ ^ 2 = -a x
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ha,
          div_eq_iff hs.ne']
        linarith only [ha x]
      intro x
      refine ⟨L x, ?_⟩
      change x - a x • w - a (L x) • w = x
      rw [hneg, neg_smul]
      abel
  have hav : a v = 1 := by
    apply (div_eq_iff hs.ne').mpr
    dsimp only [w]
    rw [inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real,
      real_inner_comm u v, hv, hu]
    ring
  refine ⟨LinearIsometryEquiv.ofSurjective I hsur, ?_⟩
  change v - a v • w = u
  simp [hav, w]

private theorem xray_frame_of_coordinate_volume
    (hcoord : MeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin 2) × ℝ =>
        WithLp.toLp 2 (Fin.cons z.2 (WithLp.ofLp z.1) : Fin 3 → ℝ))
      (volume.prod volume) volume)
    (u : Space) (hu : ‖u‖ = 1) :
    ∃ Q : EuclideanSpace ℝ (Fin 2) → Space, Isometry Q ∧
      (∀ x, inner ℝ u (Q x) = 0) ∧
      MeasurePreserving (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => Q z.1 + z.2 • u)
        ((Measure.euclideanHausdorffMeasure 2).prod volume) volume := by
  let v : Space := EuclideanSpace.single 0 1
  let Q : EuclideanSpace ℝ (Fin 2) → Space := fun x =>
    WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp x) : Fin 3 → ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have hQ : Isometry Q := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    simp [Q, EuclideanSpace.dist_eq, Fin.sum_univ_succ]
  have hp (x) : inner ℝ v (Q x) = 0 := by
    simp [Q, v, EuclideanSpace.inner_single_left]
  have he (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
      Q z.1 + z.2 • v = WithLp.toLp 2 (Fin.cons z.2 (WithLp.ofLp z.1) : Fin 3 → ℝ) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · first
      | solve | simp [Q, v]
      | change 0 + z.2 * (Pi.single (0 : Fin 3) (1 : ℝ) 0) = z.2
        simp
    · first
      | solve | simp [Q, v]
      | change z.1 j + z.2 * (Pi.single (0 : Fin 3) (1 : ℝ) j.succ) = z.1 j
        simp
  have hF : MeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin 2) × ℝ => Q z.1 + z.2 • v)
      ((Measure.euclideanHausdorffMeasure 2).prod volume) volume := by
    simpa only [he, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] using hcoord
  obtain ⟨R, hRv⟩ := xray_rotate_axis v u hv hu
  have hR : MeasurePreserving R (volume : Measure Space) volume := R.measurePreserving
  refine ⟨fun x => R (Q x), R.isometry.comp hQ, ?_, ?_⟩
  · intro x
    rw [← hRv]
    simpa using hp x
  · simpa only [Function.comp_def, map_add, map_smul, hRv] using hR.comp hF

theorem xray_price_of_coordinate_volume
    (hcoord : MeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin 2) × ℝ =>
        WithLp.toLp 2 (Fin.cons z.2 (WithLp.ofLp z.1) : Fin 3 → ℝ))
      (volume.prod volume) volume)
    {K : Set Space} {m : ℕ} {c : Fin m → Cylinder} (hc : Covers K c)
    (f : Space → ℝ≥0∞) (hf : Measurable f)
    (hline : ∀ i, ∀ p : Space, inner ℝ p (c i).axis = 0 →
      (∫⁻ t : ℝ, f (p + t • (c i).axis)) ≤ 1) :
    (volume.withDensity f) K ≤ ENNReal.ofReal (totalArea c) := by
  classical
  apply cover_bound_of_dominated_projections hc
  intro i
  let u := (c i).axis
  have hu : ‖u‖ = 1 := (c i).unit_axis
  obtain ⟨Q, hQ, hp, hframe⟩ := xray_frame_of_coordinate_volume hcoord u hu
  let E := EuclideanSpace ℝ (Fin 2)
  let ν : Measure E := Measure.euclideanHausdorffMeasure 2
  let F : E × ℝ → Space := fun z => Q z.1 + z.2 • u
  have hF : MeasurePreserving F (ν.prod volume) volume := hframe
  have hπ : Measurable (projection u) := by
    unfold projection
    fun_prop
  have hcancel (x : E) (t : ℝ) : projection u (F (x, t)) = Q x := by
    simp [F, projection, inner_add_right, real_inner_smul_right, hu, hp]
  change Measure.map (projection u) (volume.withDensity f) ≤ _
  refine Measure.le_iff.mpr ?_
  intro B hB
  let G := (projection u ⁻¹' B).indicator f
  have hG : Measurable G := hf.indicator (hπ hB)
  calc
    (Measure.map (projection u) (volume.withDensity f)) B = ∫⁻ z, G z := by
      rw [Measure.map_apply hπ hB, withDensity_apply _ (hπ hB)]
      exact (lintegral_indicator (hπ hB) _).symm
    _ = ∫⁻ z, G (F z) ∂ν.prod volume := by
      rw [← hF.map_eq, lintegral_map hG hF.measurable]
    _ = ∫⁻ x, ∫⁻ t : ℝ, G (F (x, t)) ∂volume ∂ν :=
      lintegral_prod _ (hG.comp hF.measurable).aemeasurable
    _ ≤ ∫⁻ x, (Q ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) x ∂ν := by
      apply lintegral_mono
      intro x
      by_cases hx : Q x ∈ B
      · have ho : inner ℝ (Q x) u = 0 := by rw [real_inner_comm, hp]
        have H : (∫⁻ t : ℝ, f (Q x + t • u)) ≤ 1 := hline i (Q x) ho
        simpa [G, Set.indicator, Set.mem_preimage, hcancel, hx] using H
      · simp [G, Set.indicator, Set.mem_preimage, hcancel, hx]
    _ = ν (Q ⁻¹' B) := by
      rw [lintegral_indicator (hQ.continuous.measurable hB)]
      simp
    _ = Measure.euclideanHausdorffMeasure 2 (Q '' (Q ⁻¹' B)) :=
      (hQ.euclideanHausdorffMeasure_image _).symm
    _ ≤ Measure.euclideanHausdorffMeasure 2 B :=
      measure_mono (Set.image_preimage_subset Q B)

private theorem xray_mp_symm {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y) (h : MeasurePreserving e μ ν) :
    MeasurePreserving e.symm ν μ := by
  first
  | exact h.symm e
  | exact h.symm
  | refine ⟨e.symm.measurable, ?_⟩
    rw [← h.map_eq, Measure.map_map e.symm.measurable e.measurable]
    simp [Function.comp_def]

private theorem xray_coordinate_volume_of_pi
    (hpi : ∀ n : ℕ, MeasurePreserving
      (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) volume volume) :
    MeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin 2) × ℝ =>
        WithLp.toLp 2 (Fin.cons z.2 (WithLp.ofLp z.1) : Fin 3 → ℝ))
      (volume.prod volume) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have he : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hcons (z : ℝ × (Fin 2 → ℝ)) : e.symm z = Fin.cons z.1 z.2 := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply Prod.ext
    · rfl
    · funext j
      change z.2 j = Fin.cons z.1 z.2 ((0 : Fin 3).succAbove j)
      simp
  have hi : MeasurePreserving (id : ℝ → ℝ) volume volume := by
    first | exact MeasurePreserving.id _ | exact ⟨measurable_id, Measure.map_id⟩
  have hs : MeasurePreserving (Prod.swap : (Fin 2 → ℝ) × ℝ → ℝ × (Fin 2 → ℝ))
      (volume.prod volume) (volume.prod volume) := by
    first | apply measurePreserving_prod_swap | exact?
  have h₃ := xray_mp_symm (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm (hpi 3)
  have H := h₃.comp ((xray_mp_symm e he).comp (hs.comp ((hpi 2).prod hi)))
  change MeasurePreserving (fun z : EuclideanSpace ℝ (Fin 2) × ℝ =>
    WithLp.toLp 2 (e.symm (z.2, WithLp.ofLp z.1))) (volume.prod volume) volume at H
  simpa only [hcons] using H

set_option maxHeartbeats 1600000 in
theorem xray_cover_price {K : Set Space} {m : ℕ} {c : Fin m → Cylinder}
    (hc : Covers K c) (f : Space → ℝ≥0∞) (hf : Measurable f)
    (hline : ∀ i, ∀ p : Space, inner ℝ p (c i).axis = 0 →
      (∫⁻ t : ℝ, f (p + t • (c i).axis)) ≤ 1) :
    (volume.withDensity f) K ≤ ENNReal.ofReal (totalArea c) := by
  apply xray_price_of_coordinate_volume _ hc f hf hline
  apply xray_coordinate_volume_of_pi
  intro n
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  change MeasurePreserving e.symm volume volume
  first
  | apply EuclideanSpace.volume_preserving_measurableEquiv
  | apply EuclideanSpace.volume_preserving_equiv
  | apply EuclideanSpace.volume_preserving_ofLp
  | apply PiLp.volume_preserving_ofLp
  | apply WithLp.volume_preserving_ofLp
  | apply (EuclideanSpace.basisFun (Fin n) ℝ).volume_preserving_measurableEquiv
  | apply xray_mp_symm e
    first
    | apply EuclideanSpace.volume_preserving_measurableEquiv
    | apply EuclideanSpace.volume_preserving_toLp
    | apply PiLp.volume_preserving_toLp
    | apply WithLp.volume_preserving_toLp
    | dsimp only [e]
      exact?
  | change MeasurePreserving (EuclideanSpace.measurableEquiv (Fin n)) volume volume
    exact?
  | change MeasurePreserving (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ))
      volume volume
    exact?
  | let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hb : MeasurePreserving b.toBasis.equivFun b.toBasis.addHaar volume := by exact?
    rw [b.addHaar_eq_volume] at hb
    first | exact hb | simpa [b, e] using hb
  | dsimp only [e]
    exact?
```
