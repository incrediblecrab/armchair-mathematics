```lean
open scoped RealInnerProductSpace Matrix
open Submodule

private abbrev ShadowParam := EuclideanSpace ℝ (Fin 2)

private theorem shadowParam_isometric_area (f : ShadowParam → Space)
    (hf : Isometry f) (S : Set ShadowParam) :
    area (f '' S) = (volume S).toReal := by
  have hd : Module.finrank ℝ ShadowParam = 2 := by simp [ShadowParam]
  have hv : (Measure.euclideanHausdorffMeasure (Module.finrank ℝ ShadowParam) :
      Measure ShadowParam) = volume := by
    first | exact? | symm; exact?
  have hi : Measure.euclideanHausdorffMeasure 2 (f '' S) =
      Measure.euclideanHausdorffMeasure 2 S := by
    first
    | exact hf.euclideanHausdorffMeasure_image S _
    | exact hf.euclideanHausdorffMeasure_image _ S
    | exact?
    | unfold Measure.euclideanHausdorffMeasure
      simp only [Measure.smul_apply, smul_eq_mul]
      congr 1
      exact?
  rw [hd] at hv
  rw [area, hi, hv]

private theorem shadowParam_frame_area (e : ShadowParam →ₗᵢ[ℝ] Space)
    (z : Space) (v w : ShadowParam) (S : Set ShadowParam) :
    area ((fun x : ShadowParam => z + e (x 0 • v + x 1 • w)) '' S) =
      Real.sqrt (inner ℝ v v * inner ℝ w w - (inner ℝ v w)^2) *
        (volume S).toReal := by
  classical
  let L : ShadowParam →ₗ[ℝ] ShadowParam :=
    { toFun := fun x => x 0 • v + x 1 • w
      map_add' := by
        intro x y
        change (x 0 + y 0) • v + (x 1 + y 1) • w =
          (x 0 • v + x 1 • w) + (y 0 • v + y 1 • w)
        simp only [add_smul]
        abel
      map_smul' := by
        intro r x
        change (r * x 0) • v + (r * x 1) • w = r • (x 0 • v + x 1 • w)
        rw [smul_add, smul_smul, smul_smul] }
  have hd : L.det = v 0 * w 1 - w 0 * v 1 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.det_fin_two]
    first
    | solve
        | simp [LinearMap.toMatrix_apply, L, EuclideanSpace.basisFun_apply,
            EuclideanSpace.single_apply] <;> ring
    | simp [LinearMap.toMatrix_apply, L] <;> ring
  have dot (a b : ShadowParam) :
      inner ℝ a b = a 0 * b 0 + a 1 * b 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]
  have hg : inner ℝ v v * inner ℝ w w - (inner ℝ v w)^2 = L.det^2 := by
    rw [dot v v, dot w w, dot v w, hd]
    ring
  have hL : volume (L '' S) = ENNReal.ofReal |L.det| * volume S := by
    first | exact Measure.addHaar_image_linearMap volume L S | exact?
  have hi : Isometry (fun y : ShadowParam => z + e y) := by
    first | exact (isometry_add_left z).comp e.isometry
          | intro x y; simpa using e.isometry x y
  have hS : (fun x : ShadowParam => z + e (x 0 • v + x 1 • w)) '' S =
      (fun y : ShadowParam => z + e y) '' (L '' S) := by
    rw [Set.image_image]
    rfl
  rw [hS, shadowParam_isometric_area _ hi, hL, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), hg, Real.sqrt_sq_eq_abs]

private noncomputable def shadowParam_triple (u v w : Space) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) +
  u 1 * (v 2 * w 0 - v 0 * w 2) +
  u 2 * (v 0 * w 1 - v 1 * w 0)

private theorem shadowParam_gram (u v w : Space) :
    (shadowParam_triple u v w)^2 =
      inner ℝ u u * (inner ℝ v v * inner ℝ w w - (inner ℝ v w)^2) -
      inner ℝ v v * (inner ℝ u w)^2 - inner ℝ w w * (inner ℝ u v)^2 +
      2 * inner ℝ u v * inner ℝ u w * inner ℝ v w := by
  have dot (a b : Space) : inner ℝ a b =
      a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply, mul_comm, add_assoc]
  simp only [shadowParam_triple, dot]
  ring

theorem shadowArea_affine_parameter_set (u p v w : Space) (hu : ‖u‖ = 1)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    shadowArea ((fun x : EuclideanSpace ℝ (Fin 2) => p + x 0 • v + x 1 • w) '' S) u =
      |u 0 * (v 1 * w 2 - v 2 * w 1) +
       u 1 * (v 2 * w 0 - v 0 * w 2) +
       u 2 * (v 0 * w 1 - v 1 * w 0)| * (volume S).toReal := by
  classical
  have hne : u ≠ 0 := by
    rintro rfl
    simp at hu
  let V : Submodule ℝ Space := (ℝ ∙ u)ᗮ
  have hdim : Module.finrank ℝ V = 2 := by
    have hsum : Module.finrank ℝ (ℝ ∙ u) + Module.finrank ℝ V =
        Module.finrank ℝ Space := by
      first | exact (ℝ ∙ u).finrank_add_finrank_orthogonal | exact?
    have hline : Module.finrank ℝ (ℝ ∙ u) = 1 := by
      first | exact finrank_span_singleton hne | exact?
    have hthree : Module.finrank ℝ Space = 3 := by simp [Space]
    omega
  have hperp (a : Space) : inner ℝ u (projection u a) = 0 := by
    simp [projection, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu]
  have hmem (a : Space) : projection u a ∈ V := by
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [real_inner_smul_left, hperp]
  let B : OrthonormalBasis (Fin 2) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hdim)
  let e : ShadowParam →ₗᵢ[ℝ] Space := V.subtypeₗᵢ.comp B.repr.symm.toLinearIsometry
  let q : ShadowParam := B.repr ⟨projection u v, hmem v⟩
  let t : ShadowParam := B.repr ⟨projection u w, hmem w⟩
  have hq : e q = projection u v := by simp [e, q]
  have ht : e t = projection u w := by simp [e, t]
  have hcoord (a : Space) (i : Fin 3) :
      projection u a i = a i - inner ℝ u a * u i := rfl
  have hdet : shadowParam_triple u (projection u v) (projection u w) =
      shadowParam_triple u v w := by
    simp only [shadowParam_triple, hcoord]
    ring
  have hGram : inner ℝ q q * inner ℝ t t - (inner ℝ q t)^2 =
      (shadowParam_triple u v w)^2 := by
    have H := shadowParam_gram u (projection u v) (projection u w)
    rw [hdet, hperp v, hperp w, real_inner_self_eq_norm_sq u, hu, ← hq, ← ht] at H
    simpa [e.inner_map_map] using H.symm
  unfold shadowArea
  rw [Set.image_image]
  calc
    _ = area ((fun x : ShadowParam => projection u p + e (x 0 • q + x 1 • t)) '' S) := by
      apply congrArg area
      apply Set.image_congr
      intro x _
      change projection u (p + x 0 • v + x 1 • w) =
        projection u p + e (x 0 • q + x 1 • t)
      rw [map_add, map_smul, map_smul, hq, ht]
      simp only [projection, inner_add_right, real_inner_smul_right, smul_sub,
        smul_smul, add_smul]
      abel
    _ = _ := by
      rw [shadowParam_frame_area, hGram, Real.sqrt_sq_eq_abs]
      rfl
```
