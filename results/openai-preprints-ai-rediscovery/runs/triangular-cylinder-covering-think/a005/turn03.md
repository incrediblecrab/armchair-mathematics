```lean
open scoped ENNReal

private theorem plane_chart_pullback
    (j : EuclideanSpace ℝ (Fin 2) → Space) (hj : Isometry j)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (hd : M.det ≠ 0)
    (B : Set Space) (hB : MeasurableSet B) :
    volume ((fun z : Fin 2 → ℝ => j (WithLp.toLp 2 (M.mulVec z))) ⁻¹' B) =
      ENNReal.ofReal |M.det⁻¹| *
        Measure.euclideanHausdorffMeasure 2 (B ∩ Set.range j) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let S : Set E := j ⁻¹' B
  have hs : MeasurableSet S := hB.preimage hj.continuous.measurable
  have hdim : Module.finrank ℝ E = 2 := by simp [E]
  have hv : (Measure.euclideanHausdorffMeasure 2 : Measure E) = volume := by
    rw [← hdim]
    first | exact? | symm; exact?
  have him : Measure.euclideanHausdorffMeasure 2 (j '' S) =
      Measure.euclideanHausdorffMeasure 2 S := by
    first
    | exact?
    | unfold Measure.euclideanHausdorffMeasure
      simp only [Measure.smul_apply, smul_eq_mul]
      congr 1
      exact?
  have heq : j '' S = B ∩ Set.range j := Set.image_preimage_eq_inter_range
  rw [heq, hv] at him
  have hcoord :
      MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → E) volume volume := by
    first
    | exact?
    | exact (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).symm
    | exact EuclideanSpace.volume_preserving_measurableEquiv.symm
  let A : Set (Fin 2 → ℝ) := WithLp.toLp 2 ⁻¹' S
  have hA : volume A = volume S := hcoord.measure_preimage hs.nullMeasurableSet
  have hdet : LinearMap.det M.toLin' = M.det := by simp
  change volume (M.toLin' ⁻¹' A) = _
  rw [Measure.addHaar_preimage_linearMap volume (hdet.trans_ne hd) A,
    hdet, hA, him]

/-- Convert the cost of a physical base in an affine plane into the Lebesgue
area of its parameter set. The two chart vectors need not be orthogonal or
normalized; the price is the square root of their Gram determinant. -/
theorem affine_plane_base_gram_price
    (V : Submodule ℝ Space) (hdim : Module.finrank ℝ V = 2)
    (p q : V) (o : Space) (B : Set Space) (hB : MeasurableSet B)
    (hplane : ∀ z ∈ B, z - o ∈ V)
    (J : ℝ) (hJ : 0 < J)
    (hgram : J^2 = ‖p‖^2 * ‖q‖^2 - (inner ℝ p q)^2) :
    Measure.euclideanHausdorffMeasure 2 B =
      ENNReal.ofReal J * volume
        ((fun z : Fin 2 → ℝ => o + (z 0 • (p : Space) + z 1 • (q : Space))) ⁻¹' B) := by
  classical
  let E := EuclideanSpace ℝ (Fin 2)
  let e : V ≃ₗᵢ[ℝ] E :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hdim)).repr
  let j : E → Space := fun w => o + ((e.symm w : V) : Space)
  have hj : Isometry j := by
    have hc : Isometry (fun w : V => (w : Space)) := by exact?
    exact (isometry_add_left o).comp (hc.comp e.symm.isometry)
  have hRange : B ⊆ Set.range j := by
    intro z hz
    let w : V := ⟨z-o, hplane z hz⟩
    refine ⟨e w, ?_⟩
    change o + ((e.symm (e w) : V) : Space) = z
    rw [e.symm_apply_apply]
    change o + (z-o) = z
    abel
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    !![(e p) 0, (e q) 0; (e p) 1, (e q) 1]
  have dot (v w : V) :
      (e v) 0 * (e w) 0 + (e v) 1 * (e w) 1 = inner ℝ v w := by
    calc
      _ = inner ℝ (e v) (e w) := by
        simp [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two, mul_comm]
      _ = _ := by first | exact e.inner_map_map v w | simp
  have hsq : M.det ^ 2 = J^2 := by
    rw [hgram, ← real_inner_self_eq_norm_sq p, ← real_inner_self_eq_norm_sq q,
      ← dot p p, ← dot q q, ← dot p q]
    simp [M, Matrix.det_fin_two] <;> ring
  have ha : |M.det| = J := by
    simpa only [Real.sqrt_sq_eq_abs, abs_of_pos hJ] using congrArg Real.sqrt hsq
  have hd : M.det ≠ 0 := by
    intro h
    rw [h, abs_zero] at ha
    linarith
  have hrep (z : Fin 2 → ℝ) :
      WithLp.toLp 2 (M.mulVec z) = e (z 0 • p + z 1 • q) := by
    rw [map_add, map_smul, map_smul]
    ext k
    change M.mulVec z k = z 0 * (e p) k + z 1 * (e q) k
    fin_cases k <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hfun :
      (fun z : Fin 2 → ℝ => j (WithLp.toLp 2 (M.mulVec z))) =
      (fun z : Fin 2 → ℝ => o + (z 0 • (p : Space) + z 1 • (q : Space))) := by
    funext z
    dsimp only [j]
    rw [hrep, e.symm_apply_apply]
    rfl
  have h := plane_chart_pullback j hj M hd B hB
  rw [hfun, Set.inter_eq_left.mpr hRange, abs_inv, ha] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul hJ.le, mul_inv_cancel₀ hJ.ne',
    ENNReal.ofReal_one, one_mul]
```
