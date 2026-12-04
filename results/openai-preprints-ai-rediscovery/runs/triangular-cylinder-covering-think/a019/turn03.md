```lean
open scoped NNReal ENNReal

private abbrev FootprintPlane := EuclideanSpace ℝ (Fin 2)

private theorem footprint_transplant_le
    {I X Y : Type*} [Nonempty I]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : I → X) (g : I → Y) (S : Set I)
    (h : ∀ a b, dist (g a) (g b) ≤ dist (f a) (f b)) :
    Measure.hausdorffMeasure 2 (g '' S) ≤
      Measure.hausdorffMeasure 2 (f '' S) := by
  classical
  let T : X → Y := fun x => g (Function.invFun f x)
  have hT (i : I) : T (f i) = g i := by
    have hi : f (Function.invFun f (f i)) = f i := by
      first
      | exact Function.apply_invFun_apply f i
      | exact Function.invFun_eq ⟨i, rfl⟩
      | exact?
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    simpa only [T, hi, dist_self] using h (Function.invFun f (f i)) i
  have him : T '' (f '' S) = g '' S := by
    rw [Set.image_image]
    exact Set.image_congr fun i _ => hT i
  have hdist : ∀ x ∈ f '' S, ∀ y ∈ f '' S,
      dist (T x) (T y) ≤ (1 : ℝ≥0) * dist x y := by
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩
    simpa only [hT, NNReal.coe_one, one_mul] using h a b
  have hl : LipschitzOnWith 1 T (f '' S) := by
    first
    | exact LipschitzOnWith.of_dist_le_mul hdist
    | exact lipschitzOnWith_iff_dist_le_mul.mpr hdist
    | exact?
  have hd : (0 : ℝ) ≤ 2 := by norm_num
  rw [← him]
  first
  | simpa [ENNReal.one_rpow] using hl.hausdorffMeasure_image_le hd
  | simpa [ENNReal.one_rpow] using hl.hausdorffMeasure_image_le (d := (2 : ℝ))
  | calc
      _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) *
          Measure.hausdorffMeasure 2 (f '' S) := by
        first
        | apply hl.hausdorffMeasure_image_le <;> norm_num
        | apply hl.hausdorffMeasure_image_le_mul <;> norm_num
        | exact?
      _ = _ := by simp [ENNReal.one_rpow]

private theorem footprint_image_congr
    {I X Y : Type*} [Nonempty I]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : I → X) (g : I → Y) (S : Set I)
    (h : ∀ a b, dist (f a) (f b) = dist (g a) (g b)) :
    Measure.euclideanHausdorffMeasure 2 (f '' S) =
      Measure.euclideanHausdorffMeasure 2 (g '' S) := by
  have hr : Measure.hausdorffMeasure 2 (f '' S) =
      Measure.hausdorffMeasure 2 (g '' S) :=
    le_antisymm (footprint_transplant_le g f S fun a b => (h a b).le)
      (footprint_transplant_le f g S fun a b => (h a b).ge)
  simp [Measure.euclideanHausdorffMeasure, hr]

private theorem footprint_det_price
    (L : FootprintPlane →ₗ[ℝ] FootprintPlane) (S : Set FootprintPlane) :
    Measure.euclideanHausdorffMeasure 2 (L '' S) =
      ENNReal.ofReal |LinearMap.det L| * Measure.euclideanHausdorffMeasure 2 S := by
  have hd : Module.finrank ℝ FootprintPlane = 2 := by simp [FootprintPlane]
  have : (Measure.euclideanHausdorffMeasure 2 :
      Measure FootprintPlane).IsAddHaarMeasure := by
    have H : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ FootprintPlane) :
        Measure FootprintPlane).IsAddHaarMeasure := inferInstance
    simpa only [hd] using H
  exact Measure.addHaar_image_linearMap _ L S

theorem projected_patch_norm_price
    (u p : Space) (F : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Space)
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hlen : ∀ v, ‖projection u (F v)‖ = ‖L v‖)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    shadowArea ((fun t => p + F t) '' S) u =
      |LinearMap.det L| * (Measure.euclideanHausdorffMeasure 2 S).toReal := by
  have hg (x y : FootprintPlane) :
      dist (projection u (p + F x)) (projection u (p + F y)) = dist (L x) (L y) := by
    have he : projection u (p + F x) - projection u (p + F y) =
        projection u (F (x-y)) := by
      rw [map_sub]
      simp only [projection, inner_add_right, inner_sub_right, add_smul, sub_smul]
      abel
    rw [dist_eq_norm, dist_eq_norm, he, ← L.map_sub, hlen]
  have him := footprint_image_congr (fun x => projection u (p + F x)) (fun x => L x) S hg
  unfold shadowArea area
  rw [Set.image_image, him, footprint_det_price, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

private theorem footprint_cholesky (X Y : Space) :
    ∃ r s t : ℝ, 0 ≤ r ∧ 0 ≤ t ∧ r^2 = ‖X‖^2 ∧
      r*s = inner ℝ X Y ∧ s^2 + t^2 = ‖Y‖^2 := by
  by_cases hx : X = 0
  · subst X
    exact ⟨0, 0, ‖Y‖, le_rfl, norm_nonneg _, by simp, by simp, by simp⟩
  let r := ‖X‖
  let s := inner ℝ X Y / r
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hrs : r*s = inner ℝ X Y := by
    dsimp only [s]
    field_simp [hr.ne']
  have hb : |s| ≤ ‖Y‖ := by
    dsimp only [s]
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    simpa only [r, mul_comm ‖Y‖ ‖X‖] using abs_real_inner_le_norm X Y
  have hs : s^2 ≤ ‖Y‖^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hb 2
  refine ⟨r, s, Real.sqrt (‖Y‖^2 - s^2), hr.le, Real.sqrt_nonneg _, rfl, hrs, ?_⟩
  rw [Real.sq_sqrt (sub_nonneg.mpr hs)]
  ring

private theorem footprint_combination_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B : E) (x y : ℝ) :
    ‖x • A + y • B‖^2 =
      x^2 * ‖A‖^2 + 2*x*y*(inner ℝ A B) + y^2 * ‖B‖^2 := by
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- An exact price with no target-plane chart hypotheses. It applies to a
triangle, a polygon, or a union priced once, including edge-on projections. -/
theorem projected_patch_gram_price
    (u p : Space) (F : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Space)
    (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    let X := projection u (F (b 0))
    let Y := projection u (F (b 1))
    shadowArea ((fun v => p + F v) '' S) u =
      Real.sqrt (‖X‖^2 * ‖Y‖^2 - (inner ℝ X Y)^2) *
        (Measure.euclideanHausdorffMeasure 2 S).toReal := by
  classical
  intro X Y
  let B := b.toBasis
  obtain ⟨r,s,t,hr,ht,hrr,hrs,hst⟩ := footprint_cholesky X Y
  let L : FootprintPlane →ₗ[ℝ] FootprintPlane :=
    B.constr ℝ ![r • B 0, s • B 0 + t • B 1]
  have h0 : L (B 0) = r • B 0 := by simp [L]
  have h1 : L (B 1) = s • B 0 + t • B 1 := by simp [L]
  have hdet : LinearMap.det L = r*t := by
    rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, h0, h1, Finsupp.single_apply]
  have hnB (i : Fin 2) : ‖B i‖ = 1 := by
    simpa [B] using b.orthonormal.1 i
  have horth : inner ℝ (B 0) (B 1) = 0 := by
    simpa [B] using b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have hlen (v : FootprintPlane) : ‖projection u (F v)‖ = ‖L v‖ := by
    let x := B.repr v 0
    let y := B.repr v 1
    have hv : v = x • B 0 + y • B 1 := by
      simpa only [x, y, Fin.sum_univ_two] using (B.sum_repr v).symm
    have hf : projection u (F v) = x • X + y • Y := by
      calc
        _ = projection u (F (x • B 0 + y • B 1)) :=
          congrArg (fun w => projection u (F w)) hv
        _ = _ := by
          change projection u (F (x • B 0 + y • B 1)) =
            x • projection u (F (B 0)) + y • projection u (F (B 1))
          simp only [projection, map_add, map_smul, inner_add_right, real_inner_smul_right,
            add_smul, smul_sub, smul_smul]
          abel
    have hl : L v = (x*r+y*s) • B 0 + (y*t) • B 1 := by
      calc
        _ = L (x • B 0 + y • B 1) := congrArg L hv
        _ = _ := by
          rw [map_add, map_smul, map_smul, h0, h1]
          simp only [smul_add, smul_smul, add_smul]
          abel
    have hsq : ‖projection u (F v)‖^2 = ‖L v‖^2 := by
      simp only [hf, hl, footprint_combination_sq, hnB, horth]
      rw [← hrr, ← hst, ← hrs]
      ring
    calc
      _ = Real.sqrt (‖projection u (F v)‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (‖L v‖^2) := congrArg Real.sqrt hsq
      _ = _ := Real.sqrt_sq (norm_nonneg _)
  have hgram : ‖X‖^2 * ‖Y‖^2 - (inner ℝ X Y)^2 = (r*t)^2 := by
    rw [← hrr, ← hst, ← hrs]
    ring
  rw [projected_patch_norm_price u p F L hlen S, hdet, hgram,
    abs_of_nonneg (mul_nonneg hr ht), Real.sqrt_sq (mul_nonneg hr ht)]
```
