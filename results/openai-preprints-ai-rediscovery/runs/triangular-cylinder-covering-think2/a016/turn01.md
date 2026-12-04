```lean
private abbrev MaskPlane := EuclideanSpace ℝ (Fin 2)

private theorem mask_isometric_image
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (f : X → Y) (hf : Isometry f) (s : Set X) :
    Measure.euclideanHausdorffMeasure 2 (f '' s) =
      Measure.euclideanHausdorffMeasure 2 s := by
  first
  | exact hf.euclideanHausdorffMeasure_image s
  | exact?
  | unfold Measure.euclideanHausdorffMeasure
    simp only [Measure.smul_apply, smul_eq_mul]
    first
    | rw [hf.hausdorffMeasure_image]
    | congr 1 <;> exact?

private theorem mask_area_of_equal_distances
    (g : MaskPlane → Space) (L : MaskPlane →ₗ[ℝ] MaskPlane)
    (s : Set MaskPlane)
    (h : ∀ x y, dist (g x) (g y) = dist (L x) (L y)) :
    area (g '' s) = |LinearMap.det L| * (volume s).toReal := by
  classical
  let R : Set MaskPlane := Set.range L
  let pick (z : R) : MaskPlane := Classical.choose z.property
  have hp (z : R) : L (pick z) = z.val := Classical.choose_spec z.property
  let j (z : R) := g (pick z)
  let q (x : MaskPlane) : R := ⟨L x, x, rfl⟩
  have hj : Isometry j := isometry_iff_dist_eq.mpr fun x y => by
    change dist (g (pick x)) (g (pick y)) = dist x.val y.val
    simp only [h, hp]
  have hq (x : MaskPlane) : j (q x) = g x := by
    apply dist_eq_zero.mp
    calc
      dist (j (q x)) (g x) = dist (L (pick (q x))) (L x) := h _ _
      _ = 0 := by simpa only [hp] using (dist_self (L x))
  have h₁ : j '' (q '' s) = g '' s := by
    simp only [Set.image_image, Function.comp_def, hq]
  have h₂ : (Subtype.val : R → MaskPlane) '' (q '' s) = L '' s := by
    simp only [Set.image_image, Function.comp_def, q]
  have hi : Isometry (Subtype.val : R → MaskPlane) := fun _ _ => rfl
  have hplane : (Measure.euclideanHausdorffMeasure 2 : Measure MaskPlane) = volume := by
    have hd : Module.finrank ℝ MaskPlane = 2 := by simp [MaskPlane]
    first
    | exact?
    | rw [← hd]
      exact?
  have hdet : (volume : Measure MaskPlane) (L '' s) =
      ENNReal.ofReal |LinearMap.det L| * volume s := by
    first
    | exact Measure.addHaar_image_linearMap _ _ _
    | exact?
    | rw [mul_comm]; exact?
  unfold area
  rw [← h₁, mask_isometric_image j hj,
    ← mask_isometric_image (Subtype.val : R → MaskPlane) hi (q '' s),
    h₂, hplane, hdet, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Price a whole planar mask, including a union of overlapping polygonal cells,
after projecting it along `u`. The certificate is a quadratic-form identity;
it does not require charts on the perpendicular plane or invertibility of `L`. -/
theorem projectedMask_price_by_gram
    (u p : Space) (hu : ‖u‖ = 1)
    (F : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Space)
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (s : Set (EuclideanSpace ℝ (Fin 2)))
    (hL : ∀ x, ‖L x‖ ^ 2 = ‖F x‖ ^ 2 - (inner ℝ u (F x)) ^ 2) :
    shadowArea ((fun x => p + F x) '' s) u =
      |LinearMap.det L| * (volume s).toReal := by
  let g (x : MaskPlane) := projection u (p + F x)
  have hn (z : Space) :
      ‖projection u z‖ ^ 2 = ‖z‖ ^ 2 - (inner ℝ u z) ^ 2 := by
    have hc : inner ℝ z u = inner ℝ u z := by apply real_inner_comm
    simp only [projection, norm_sub_sq_real, norm_smul, real_inner_smul_right,
      Real.norm_eq_abs, hu, mul_one, sq_abs, hc]
    ring
  have hs (x y : MaskPlane) : g x - g y = projection u (F (x - y)) := by
    simp only [g, projection, map_sub, inner_sub_right, inner_add_right,
      add_smul, sub_smul]
    abel
  have hd (x y : MaskPlane) : dist (g x) (g y) = dist (L x) (L y) := by
    rw [dist_eq_norm, dist_eq_norm, hs, ← map_sub]
    have H := (hn (F (x - y))).trans (hL (x - y)).symm
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt H
  unfold shadowArea
  rw [Set.image_image]
  exact mask_area_of_equal_distances g L s hd
```
