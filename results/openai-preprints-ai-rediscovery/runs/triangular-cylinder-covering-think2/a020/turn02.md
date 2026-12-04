```lean
#find Measure.euclideanHausdorffMeasure _ (_ '' _) = _
#find Measure.euclideanHausdorffMeasure _ = (volume : Measure (EuclideanSpace ℝ (Fin _)))
#find (volume : Measure (EuclideanSpace ℝ (Fin _))) = Measure.euclideanHausdorffMeasure _
#find Measure.hausdorffMeasure _ (_ '' _) = Measure.hausdorffMeasure _ _

private theorem quotientPatch_plane_volume :
    (Measure.euclideanHausdorffMeasure 2 : Measure (EuclideanSpace ℝ (Fin 2))) = volume := by
  let E := EuclideanSpace ℝ (Fin 2)
  change (Measure.euclideanHausdorffMeasure 2 : Measure E) = volume
  have hd : Module.finrank ℝ E = 2 := by simp [E]
  first
  | solve | simp [E]
  | exact?
  | symm; exact?
  | rw [← hd]; first | exact? | symm; exact? | solve | simp
  | unfold Measure.euclideanHausdorffMeasure
    trace_state
    first | solve | simp [E] | exact? | symm; exact?

private theorem quotientPatch_isometric_image
    (j : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] Space)
    (T : Set (EuclideanSpace ℝ (Fin 2))) (hT : IsCompact T) :
    Measure.euclideanHausdorffMeasure 2 (j '' T) = volume T := by
  have hj := j.isometry
  have hm := hT.isClosed.measurableSet
  calc
    _ = Measure.euclideanHausdorffMeasure 2 T := by
      first
      | rw [hj.euclideanHausdorffMeasure_image]
      | exact?
      | unfold Measure.euclideanHausdorffMeasure
        simp only [Measure.smul_apply, smul_eq_mul]
        trace_state
        first
        | rw [hj.hausdorffMeasure_image]
        | rw [hj.hausdorffMeasure_image_eq]
        | congr 1 <;> first | exact? | symm; exact?
    _ = volume T := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) => μ T)
      quotientPatch_plane_volume

theorem cylinder_of_compact_quotient_patch
    (u : Space) (hu : ‖u‖ = 1)
    (f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Space)
    (q : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hS : IsCompact S)
    (hq : ∀ x, ‖q x‖ ^ 2 = ‖f x‖ ^ 2 - (inner ℝ u (f x)) ^ 2) :
    ∃ c : Cylinder, c.axis = u ∧ c.base = projection u '' (f '' S) ∧
      c.carrier = {z | ∃ x ∈ S, ∃ t : ℝ, z = f x + t • u} ∧
      area c.base = |q.toLinearMap.det| * (volume S).toReal := by
  let E := EuclideanSpace ℝ (Fin 2)
  let p : E →ₗ[ℝ] Space :=
    { toFun := fun x => projection u (f x)
      map_add' := by
        intro x y
        simp only [projection, map_add, inner_add_right, add_smul]
        abel
      map_smul' := by
        intro r x
        simp [projection, real_inner_smul_right, smul_sub, smul_smul] }
  have hn (x : E) : ‖p x‖ = ‖q x‖ := by
    have h : ‖p x‖ ^ 2 = ‖f x‖ ^ 2 - (inner ℝ u (f x)) ^ 2 := by
      change ‖f x - (inner ℝ u (f x)) • u‖ ^ 2 = _
      rw [norm_sub_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_smul_right, real_inner_comm (f x) u]
      ring
    nlinarith only [h, hq x, norm_nonneg (p x), norm_nonneg (q x)]
  let j : E →ₗᵢ[ℝ] Space :=
    { toLinearMap := p.comp q.symm.toLinearMap
      norm_map' := fun x => by
        change ‖p (q.symm x)‖ = ‖x‖
        rw [hn, q.apply_symm_apply] }
  have himage : p '' S = j '' (q '' S) := by
    rw [Set.image_image]
    apply Set.image_congr
    intro x _
    change p x = p (q.symm (q x))
    rw [q.symm_apply_apply]
  have hlin : volume (q '' S) = ENNReal.ofReal |q.toLinearMap.det| * volume S := by
    change volume (q.toLinearMap '' S) = _
    first
    | exact Measure.addHaar_image_linearMap volume q.toLinearMap S
    | exact q.toLinearMap.addHaar_image volume S
    | exact?
  have hqS : IsCompact (q '' S) :=
    hS.image q.toLinearMap.continuous_of_finiteDimensional
  have hprice : Measure.euclideanHausdorffMeasure 2 (p '' S) =
      ENNReal.ofReal |q.toLinearMap.det| * volume S := by
    rw [himage]
    exact (quotientPatch_isometric_image j (q '' S) hqS).trans hlin
  have hpS : IsCompact (p '' S) := hS.image p.continuous_of_finiteDimensional
  let c : Cylinder :=
    { axis := u
      base := p '' S
      unit_axis := hu
      perpendicular := by
        rintro _ ⟨x, _, rfl⟩
        change inner ℝ u (f x - (inner ℝ u (f x)) • u) = 0
        simp [inner_sub_right, real_inner_smul_right, hu]
      measurable := hpS.isClosed.measurableSet
      finite_area := by
        rw [hprice]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS.measure_lt_top.ne }
  refine ⟨c, rfl, ?_, ?_, ?_⟩
  · rw [Set.image_image]
    rfl
  · ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, r, rfl⟩
      refine ⟨x, hx, r - inner ℝ u (f x), ?_⟩
      change f x - (inner ℝ u (f x)) • u + r • u =
        f x + (r - inner ℝ u (f x)) • u
      rw [sub_smul]
      abel
    · rintro ⟨x, hx, t, rfl⟩
      refine ⟨p x, ⟨x, hx, rfl⟩, t + inner ℝ u (f x), ?_⟩
      change f x + t • u =
        f x - (inner ℝ u (f x)) • u + (t + inner ℝ u (f x)) • u
      rw [add_smul]
      abel
  · change (Measure.euclideanHausdorffMeasure 2 (p '' S)).toReal = _
    rw [hprice, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
```
