```lean
open scoped ENNReal

local notation "RepairPlane" => EuclideanSpace ℝ (Fin 2)

/-- A Gram factor `M` prices an oblique repair in its intercept coordinates.
The resulting cylinder has exactly the prescribed lines, including on the
boundary of the intercept set. -/
theorem obliqueIntercept_cylinder_of_gram
    (u : Space) (hu : ‖u‖ = 1) (F : RepairPlane →ₗ[ℝ] Space)
    (M : RepairPlane ≃ₗ[ℝ] RepairPlane)
    (hM : ∀ p, ‖M p‖ ^ 2 = ‖F p‖ ^ 2 - (inner ℝ u (F p)) ^ 2)
    (B : Set RepairPlane) (hB : MeasurableSet B) (hfin : volume B ≠ ⊤) :
    ∃ c : Cylinder, c.axis = u ∧
      c.carrier = {z | ∃ p ∈ B, ∃ r : ℝ, z = F p + r • u} ∧
      area c.base = |LinearMap.det M.toLinearMap| * (volume B).toReal := by
  classical
  let T (p : RepairPlane) := projection u (F p)
  have hnorm (p : RepairPlane) : ‖T p‖ = ‖M p‖ := by
    have hs : ‖T p‖ ^ 2 = ‖F p‖ ^ 2 - (inner ℝ u (F p)) ^ 2 := by
      simp only [T, projection, norm_sub_sq_real, norm_smul, hu, mul_one,
        Real.norm_eq_abs, sq_abs, real_inner_smul_right, real_inner_comm (F p) u]
      ring
    simpa only [Real.sqrt_sq (norm_nonneg _)] using
      congrArg Real.sqrt (hs.trans (hM p).symm)
  have hsub (p q : RepairPlane) : T (p - q) = T p - T q := by
    simp only [T, projection, map_sub, inner_sub_right, sub_smul]
    abel
  let j (p : RepairPlane) := T (M.symm p)
  have hj : Isometry j := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (T (M.symm x)) (T (M.symm y)) = dist x y
    simp only [dist_eq_norm, ← hsub, hnorm, map_sub, M.apply_symm_apply]
  let W := M '' B
  have mW : MeasurableSet W := by
    have he : W = M.symm ⁻¹' B := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        change M.symm (M q) ∈ B
        simpa using hq
      · intro hp
        exact ⟨M.symm p, hp, M.apply_symm_apply p⟩
    rw [he]
    exact hB.preimage M.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  have mBase : MeasurableSet (j '' W) :=
    hj.isClosedEmbedding.measurableEmbedding.measurableSet_image' W mW
  have hplane (s : Set RepairPlane) :
      Measure.euclideanHausdorffMeasure 2 (j '' s) = volume s := by
    calc
      _ = Measure.euclideanHausdorffMeasure 2 s := by
        first
        | exact hj.euclideanHausdorffMeasure_image _ _
        | exact?
        | unfold Measure.euclideanHausdorffMeasure
          simp only [Measure.smul_apply, smul_eq_mul]
          congr 1
          exact?
      _ = _ := by
        have hd : Module.finrank ℝ RepairPlane = 2 := by simp
        have he : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ RepairPlane) :
            Measure RepairPlane) = volume := by exact?
        rw [hd] at he
        rw [he]
  have hW : volume W = ENNReal.ofReal |LinearMap.det M.toLinearMap| * volume B := by
    change volume (M.toLinearMap '' B) = _
    first | exact Measure.addHaar_image_linearMap volume _ _ | exact?
  have hbase : j '' W = T '' B := by
    ext z
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, by simp [j]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨M p, ⟨p, hp, rfl⟩, by simp [j]⟩
  let c : Cylinder := {
    axis := u
    unit_axis := hu
    base := j '' W
    perpendicular := by
      rw [hbase]
      rintro _ ⟨p, _, rfl⟩
      simp [T, projection, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hu]
    measurable := mBase
    finite_area := by
      rw [hplane, hW]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin }
  refine ⟨c, rfl, ?_, ?_⟩
  · ext z
    change (∃ b ∈ j '' W, ∃ r : ℝ, z = b + r • u) ↔ _
    rw [hbase]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, r, rfl⟩
      refine ⟨p, hp, r - inner ℝ u (F p), ?_⟩
      simp only [T, projection, sub_smul]
      abel
    · rintro ⟨p, hp, r, rfl⟩
      refine ⟨T p, ⟨p, hp, rfl⟩, r + inner ℝ u (F p), ?_⟩
      simp only [T, projection, add_smul]
      abel
  · change (Measure.euclideanHausdorffMeasure 2 (j '' W)).toReal = _
    rw [hplane, hW, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
```
