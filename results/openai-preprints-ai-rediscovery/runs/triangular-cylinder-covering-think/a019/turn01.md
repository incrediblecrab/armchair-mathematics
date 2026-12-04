```lean
private abbrev FootprintPlane := EuclideanSpace ℝ (Fin 2)

private theorem footprint_isometry_price
    (j : FootprintPlane → Space) (hj : Isometry j) (S : Set FootprintPlane) :
    Measure.euclideanHausdorffMeasure 2 (j '' S) =
      Measure.euclideanHausdorffMeasure 2 S := by
  first
  | exact hj.euclideanHausdorffMeasure_image _ _
  | have h : Measure.hausdorffMeasure 2 (j '' S) =
        Measure.hausdorffMeasure 2 S := by
      first | exact hj.hausdorffMeasure_image _ _ | exact?
    simp [Measure.euclideanHausdorffMeasure, Measure.smul_apply, h]

set_option maxHeartbeats 800000 in
private theorem footprint_det_price
    (L : FootprintPlane →ₗ[ℝ] FootprintPlane) (S : Set FootprintPlane) :
    Measure.euclideanHausdorffMeasure 2 (L '' S) =
      ENNReal.ofReal |LinearMap.det L| * Measure.euclideanHausdorffMeasure 2 S := by
  have hd : Module.finrank ℝ FootprintPlane = 2 := by simp [FootprintPlane]
  first
  | exact Measure.addHaar_image_linearMap _ L S
  | haveI : (Measure.euclideanHausdorffMeasure 2 :
        Measure FootprintPlane).IsAddHaarMeasure := by
      first
      | infer_instance
      | have h : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ FootprintPlane) :
            Measure FootprintPlane).IsAddHaarMeasure := by
          first | infer_instance | exact?
        simpa only [hd] using h
      | have h : (Measure.euclideanHausdorffMeasure 2 : Measure FootprintPlane) =
            volume := by first | exact? | symm; exact?
        rw [h]
        infer_instance
    first | exact Measure.addHaar_image_linearMap _ L S | exact?
  | haveI : (Measure.hausdorffMeasure (Module.finrank ℝ FootprintPlane) :
        Measure FootprintPlane).IsAddHaarMeasure := by first | infer_instance | exact?
    have h := Measure.addHaar_image_linearMap
      (Measure.hausdorffMeasure (Module.finrank ℝ FootprintPlane) : Measure FootprintPlane) L S
    rw [hd] at h
    simp [Measure.euclideanHausdorffMeasure, Measure.smul_apply, h, mul_left_comm,
      mul_comm, mul_assoc]

/-- Prices an entire projected polygonal patch (or union of patches) in a single
orthonormal chart. In particular, taking `S` to be the same reference triangle
for all facets leaves just the absolute determinants to compare. -/
theorem projected_patch_determinant_price
    (u p : Space) (F : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Space)
    (e : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] Space)
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hchart : ∀ t, projection u (F t) = e (L t))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    shadowArea ((fun t => p + F t) '' S) u =
      |LinearMap.det L| * (Measure.euclideanHausdorffMeasure 2 S).toReal := by
  let j : FootprintPlane → Space := fun x => projection u p + e x
  have hj : Isometry j := by
    apply Isometry.of_dist_eq
    intro x y
    simpa [j, dist_eq_norm] using e.isometry.dist_eq x y
  have him : projection u '' ((fun t => p + F t) '' S) = j '' (L '' S) := by
    rw [Set.image_image, Set.image_image]
    apply Set.image_congr
    intro x _
    change projection u (p + F x) = projection u p + e (L x)
    rw [← hchart x]
    simp only [projection, inner_add_right, add_smul]
    abel
  unfold shadowArea area
  rw [him, footprint_isometry_price j hj, footprint_det_price,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
```
