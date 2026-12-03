```lean
open scoped ENNReal
open Set MeasureTheory

abbrev MedianE := EuclideanSpace ℝ (Fin 2)

theorem median_chart_exists (u : Space) (hu : ‖u‖ = 1) :
    ∃ e : MedianE →ₗᵢ[ℝ] Space, Set.range e = {z | inner ℝ u z = 0} := by
  let W := (ℝ ∙ u)ᗮ
  haveI : Fact (Module.finrank ℝ Space = 2+1) := ⟨by simp [Space]⟩
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  have hd : Module.finrank ℝ W = 2 := Submodule.finrank_orthogonal_span_singleton hn
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hd)
  let e : MedianE →ₗᵢ[ℝ] Space := W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  refine ⟨e, ?_⟩
  ext z
  change (∃ x : MedianE, ((b.repr.symm x : W) : Space) = z) ↔ inner ℝ u z = 0
  constructor
  · rintro ⟨x, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b.repr.symm x).property
  · intro h
    let w : W := ⟨z, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h⟩
    exact ⟨b.repr w, by simp [w]⟩

noncomputable def medDet (u v w : Space) : ℝ :=
  (![u.ofLp,v.ofLp,w.ofLp] : Matrix (Fin 3) (Fin 3) ℝ).det

theorem median_chart_det (u : Space) (hu : ‖u‖ = 1)
    (e : MedianE →ₗᵢ[ℝ] Space) (a b : MedianE)
    (ha : inner ℝ u (e a) = 0) (hb : inner ℝ u (e b) = 0) :
    |medDet u (e a) (e b)| = |a 0 * b 1 - a 1 * b 0| := by
  let r : Fin 3 → Space := ![u,e a,e b]
  let R : Matrix (Fin 3) (Fin 3) ℝ := fun i => (r i).ofLp
  have gram (i j : Fin 3) : (R * R.transpose) i j = inner ℝ (r j) (r i) := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, R]
  have h := Matrix.det_mul R R.transpose
  rw [Matrix.det_transpose, Matrix.det_fin_three (R * R.transpose)] at h
  simp only [gram] at h
  simp [r, ha, hb, e.inner_map_map, real_inner_self_eq_norm_sq u, hu] at h
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h
  have hsq : R.det ^ 2 = (a 0 * b 1 - a 1 * b 0)^2 := by
    nlinarith only [h]
  change |R.det| = _
  simpa only [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt hsq

theorem median_project_det (u v w : Space) :
    medDet u (projection u v) (projection u w) = medDet u v w := by
  simp [medDet, Matrix.det_fin_three, projection, PiLp.sub_apply, PiLp.smul_apply] <;> ring

theorem median_parameter_volume (S : Set VoxelPlane) :
    volume (WithLp.toLp 2 '' S : Set MedianE) = volume S := by
  have he : (WithLp.toLp 2 '' S : Set MedianE) = WithLp.ofLp ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨x.ofLp,hx,rfl⟩
  rw [he]
  exact (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage_emb
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.measurableEmbedding S

theorem median_projected_sheet_area (u o v w : Space) (hu : ‖u‖ = 1)
    (S : Set VoxelPlane) :
    Measure.euclideanHausdorffMeasure 2
      ((fun p : VoxelPlane => projection u (o + p 0 • v + p 1 • w)) '' S) =
      ENNReal.ofReal |medDet u v w| * volume S := by
  obtain ⟨e,he⟩ := median_chart_exists u hu
  have hp (z : Space) : inner ℝ u (projection u z) = 0 := by
    simp [projection, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]
  have lift (z : Space) : ∃ a, e a = projection u z := by
    change projection u z ∈ Set.range e
    rw [he]
    exact hp z
  obtain ⟨c,hc⟩ := lift o
  obtain ⟨a,ha⟩ := lift v
  obtain ⟨b,hb⟩ := lift w
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a 0,b 0;a 1,b 1]
  have hlin (p : VoxelPlane) : WithLp.toLp 2 (M.toLin' p) = p 0 • a + p 1 • b := by
    ext i
    fin_cases i <;>
      simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        PiLp.add_apply, PiLp.smul_apply] <;> ring
  let g : MedianE → Space := fun x => e (c + x)
  have hg : Isometry g := e.isometry.comp (isometry_add_left c)
  have hfun : (fun p : VoxelPlane => projection u (o + p 0 • v + p 1 • w)) =
      g ∘ WithLp.toLp 2 ∘ M.toLin' := by
    funext p
    change _ = e (c + WithLp.toLp 2 (M.toLin' p))
    rw [hlin, map_add, map_add, map_smul, map_smul, hc, ha, hb]
    simp [projection, inner_add_right, inner_smul_right, add_smul, mul_smul] <;> module
  have hd := median_chart_det u hu e a b (ha ▸ hp v) (hb ▸ hp w)
  rw [ha,hb,median_project_det] at hd
  rw [hfun, Set.image_comp, Set.image_comp, hg.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, median_parameter_volume,
    Measure.addHaar_image_linearMap, ← LinearMap.det_toMatrix']
  simp [M, Matrix.det_fin_two, hd, mul_comm]

theorem median_signs (x y t : ℝ) :
    ∃ s q : ℝ, (s = 1 ∨ s = -1) ∧ (q = 2 ∨ q = -2) ∧
      |x - s*y - q*t| = |x| + |y| + 2*|t| := by
  rcases le_total 0 x with hx | hx <;>
    rcases le_total 0 y with hy | hy <;>
      rcases le_total 0 t with ht | ht
  · refine ⟨-1,-2,Or.inr rfl,Or.inr rfl,?_⟩
    rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg ht, abs_of_nonneg (by linarith : 0 ≤ x - -1*y - -2*t)]; ring
  · refine ⟨-1,2,Or.inr rfl,Or.inl rfl,?_⟩
    rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonpos ht, abs_of_nonneg (by linarith : 0 ≤ x - -1*y - 2*t)]; ring
  · refine ⟨1,-2,Or.inl rfl,Or.inr rfl,?_⟩
    rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg ht, abs_of_nonneg (by linarith : 0 ≤ x - 1*y - -2*t)]; ring
  · refine ⟨1,2,Or.inl rfl,Or.inl rfl,?_⟩
    rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos ht, abs_of_nonneg (by linarith : 0 ≤ x - 1*y - 2*t)]; ring
  · refine ⟨1,2,Or.inl rfl,Or.inl rfl,?_⟩
    rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonneg ht, abs_of_nonpos (by linarith : x - 1*y - 2*t ≤ 0)]; ring
  · refine ⟨1,-2,Or.inl rfl,Or.inr rfl,?_⟩
    rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos ht, abs_of_nonpos (by linarith : x - 1*y - -2*t ≤ 0)]; ring
  · refine ⟨-1,2,Or.inr rfl,Or.inl rfl,?_⟩
    rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg ht, abs_of_nonpos (by linarith : x - -1*y - 2*t ≤ 0)]; ring
  · refine ⟨-1,-2,Or.inr rfl,Or.inr rfl,?_⟩
    rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos ht, abs_of_nonpos (by linarith : x - -1*y - -2*t ≤ 0)]; ring

theorem median_diameter_bound (X Y H : Space) (x y t D : ℝ)
    (hX : ‖X‖ ≤ D/2) (hY : ‖Y‖ ≤ D/2) (hH : ‖H‖ ≤ D)
    (hu : ‖x • X + y • Y + t • H‖ = 1) :
    1 ≤ D/2 * (|x| + |y| + 2*|t|) := by
  calc
    1 = _ := hu.symm
    _ ≤ (‖x • X‖ + ‖y • Y‖) + ‖t • H‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ = |x| * ‖X‖ + |y| * ‖Y‖ + |t| * ‖H‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ |x| * (D/2) + |y| * (D/2) + |t| * D := by gcongr
    _ = _ := by ring
```
