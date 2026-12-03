import Mathlib

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace Problem

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def simplex (d : ℕ) : Set (E d) :=
  convexHull ℝ (insert 0 (range fun i : Fin d => EuclideanSpace.single i (1 : ℝ)))

def IsConvexBody {d : ℕ} (K : Set (E d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def project {d : ℕ} (u : E d) : E d →L[ℝ] E d :=
  (ℝ ∙ u)ᗮ.starProjection

noncomputable def projectionVolume {d : ℕ} (K : Set (E d)) (u : E d) : ℝ :=
  (Measure.euclideanHausdorffMeasure (d - 1) (project u '' K)).toReal

def projectionBody {d : ℕ} (K : Set (E d)) : Set (E d) :=
  {x | ∀ u : E d, ‖u‖ = 1 → ⟪u, x⟫ ≤ projectionVolume K u}

noncomputable def bodyVolume {d : ℕ} (K : Set (E d)) : ℝ := (volume K).toReal

noncomputable def ratio {d : ℕ} (K : Set (E d)) : ℝ :=
  bodyVolume (projectionBody K) / bodyVolume K ^ (d - 1)

def P : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ K : Set (E d), IsConvexBody K → ratio K ≤ ratio (simplex d)


noncomputable def ax {d : ℕ} (i : Fin d) : E d := EuclideanSpace.single i 1

theorem project_unit_apply {d : ℕ} {u : E d} (hu : ‖u‖ = 1) (x : E d) :
    project u x = x - ⟪u, x⟫ • u := by
  simp [project, Submodule.starProjection_orthogonal,
    Submodule.starProjection_unit_singleton ℝ hu]

theorem ax_unit {d : ℕ} (i : Fin d) : ‖ax i‖ = 1 := by simp [ax]

theorem ax_inner {d : ℕ} (i j : Fin d) :
    ⟪ax i, ax j⟫ = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [ax, EuclideanSpace.inner_single_left, h]

theorem project_ax_ax {d : ℕ} (i j : Fin d) :
    project (ax i) (ax j) = if i = j then 0 else ax j := by
  rw [project_unit_apply (ax_unit i), ax_inner]
  split_ifs with h
  · simp [h]
  · simp

noncomputable def diffDir {d : ℕ} (i j : Fin d) : E d :=
  (Real.sqrt 2)⁻¹ • (ax i - ax j)

theorem diffDir_unit {d : ℕ} {i j : Fin d} (h : i ≠ j) : ‖diffDir i j‖ = 1 := by
  have he : ‖ax i - ax j‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, ax_inner, if_neg h, ax_unit, ax_unit]
    norm_num
  have hs : ‖ax i - ax j‖ = Real.sqrt 2 := by
    nlinarith [norm_nonneg (ax i - ax j), Real.sqrt_nonneg 2,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp [diffDir, norm_smul, hs, Real.norm_eq_abs, abs_of_nonneg, Real.sqrt_nonneg,
    Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]

theorem invsqrt_mul : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1/2 : ℝ) := by
  rw [← mul_inv_rev, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem project_diff_ax {d : ℕ} {i j : Fin d} (h : i ≠ j) (k : Fin d) :
    project (diffDir i j) (ax k) =
      if k = i ∨ k = j then (1/2 : ℝ) • (ax i + ax j) else ax k := by
  rw [project_unit_apply (diffDir_unit h)]
  simp only [diffDir, real_inner_smul_left, inner_sub_left, ax_inner, smul_smul]
  rw [mul_right_comm, invsqrt_mul]
  by_cases hi : k = i
  · subst k
    simp [h.symm]
    module
  · by_cases hj : k = j
    · subst k
      simp [h]
      module
    · simp [hi, hj, Ne.symm hi, Ne.symm hj]

noncomputable def synthesis {m n : ℕ} (b : Fin m → E n) : E m →ₗ[ℝ] E n where
  toFun x := ∑ k, x.ofLp k • b k
  map_add' x y := by
    change (∑ k, (x.ofLp k + y.ofLp k) • b k) = _
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    change (∑ k, (c * x.ofLp k) • b k) = c • ∑ k, x.ofLp k • b k
    simp [Finset.smul_sum, smul_smul]

theorem synthesis_ax {m n : ℕ} (b : Fin m → E n) (k : Fin m) :
    synthesis b (ax k) = b k := by
  change (∑ l, (ax k).ofLp l • b l) = _
  rw [Finset.sum_eq_single k]
  · simp [ax]
  · intro l _ hl
    simp [ax, hl, Ne.symm hl]
  · simp

theorem synthesis_isometry {m n : ℕ} (b : Fin m → E n)
    (hb : ∀ k l, ⟪b k,b l⟫ = if k = l then 1 else 0) :
    Isometry (synthesis b) := by
  have hn (z : E m) : ‖synthesis b z‖ = ‖z‖ := by
    have hh : ⟪synthesis b z,synthesis b z⟫ = ⟪z,z⟫ := by
      change ⟪∑ k, z.ofLp k • b k, ∑ k, z.ofLp k • b k⟫ = _
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hb]
      first
      | change _ = ∑ k, z.ofLp k * z.ofLp k
        simp [mul_ite, Finset.mul_sum]
      | simp [PiLp.inner_apply, Real.inner_apply, mul_ite, Finset.mul_sum]
    simp only [real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (synthesis b z), norm_nonneg z]
  apply isometry_iff_dist_eq.mpr
  intro x y
  simpa only [dist_eq_norm, ← map_sub] using hn (x-y)

theorem linearImage_simplex {m n : ℕ} (F : E m →ₗ[ℝ] E n) :
    F '' simplex m = convexHull ℝ (insert 0 (range fun k => F (ax k))) := by
  unfold simplex
  rw [LinearMap.image_convexHull, Set.image_insert_eq, map_zero, ← Set.range_comp]
  rfl

theorem above_ne {m : ℕ} (i : Fin (m+1)) (k : Fin m) : i.succAbove k ≠ i := by
  first | exact i.succAbove_ne k | exact?

theorem above_inj {m : ℕ} (i : Fin (m+1)) : Function.Injective i.succAbove := by
  first | exact i.succAbove_right_injective | exact?

theorem above_full {m : ℕ} (i k : Fin (m+1)) :
    k = i ∨ ∃ l, i.succAbove l = k := by
  induction k using Fin.succAboveCases i <;> first | exact Or.inl rfl | exact Or.inr ⟨_,rfl⟩

theorem projected_from_columns {m : ℕ} (i : Fin (m+1)) (u : E (m+1))
    (F : E m →ₗ[ℝ] E (m+1))
    (hf : ∀ t, F (ax t) = project u (ax (i.succAbove t)))
    (hi : project u (ax i) = 0 ∨ ∃ t, F (ax t) = project u (ax i)) :
    project u '' simplex (m+1) = F '' simplex m := by
  change (project u).toLinearMap '' simplex (m+1) = _
  rw [linearImage_simplex, linearImage_simplex]
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_range]
  constructor
  · rintro (hz | ⟨k,rfl⟩)
    · exact Or.inl hz
    · rcases above_full i k with h | ⟨l,rfl⟩
      · subst k; exact hi
      · exact Or.inr ⟨l, hf l⟩
  · rintro (hz | ⟨k,rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨i.succAbove k, (hf k).symm⟩

theorem coord_projection_measure {m : ℕ} (i : Fin (m+1)) :
    projectionVolume (simplex (m+1)) (ax i) =
      (Measure.euclideanHausdorffMeasure m (simplex m)).toReal := by
  let b : Fin m → E (m+1) := fun k => ax (i.succAbove k)
  have hb (k l : Fin m) : ⟪b k,b l⟫ = if k = l then 1 else 0 := by
    simp only [b, ax_inner, (above_inj i).eq_iff]
  have hf (t : Fin m) : synthesis b (ax t) = project (ax i) (ax (i.succAbove t)) := by
    simp [synthesis_ax, b, project_ax_ax, Ne.symm (above_ne i t)]
  have he := projected_from_columns i (ax i) (synthesis b) hf
    (Or.inl (by simp [project_ax_ax]))
  unfold projectionVolume
  rw [he, (synthesis_isometry b hb).euclideanHausdorffMeasure_image]
  simp

noncomputable def diagScale {m : ℕ} (j : Fin m) (t : ℝ) : E m →ₗ[ℝ] E m :=
  synthesis fun k => (if k = j then t else 1) • ax k

noncomputable def tilted {m : ℕ} (i : Fin (m+1)) (j k : Fin m) : E (m+1) :=
  if k = j then (Real.sqrt 2)⁻¹ • (ax i + ax (i.succAbove j)) else ax (i.succAbove k)

theorem tilted_inner {m : ℕ} (i : Fin (m+1)) (j k l : Fin m) :
    ⟪tilted i j k,tilted i j l⟫ = if k = l then 1 else 0 := by
  have hne (t : Fin m) := Ne.symm (above_ne i t)
  by_cases hk : k = j <;> by_cases hl : l = j
  · subst k; subst l
    simp only [tilted, if_pos rfl, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, inner_add_right, ax_inner, if_neg (hne j), if_neg (above_ne i j)]
    nlinarith [invsqrt_mul]
  · subst k
    simp [tilted, hl, Ne.symm hl, real_inner_smul_left, inner_add_left, ax_inner, hne,
      (above_inj i).eq_iff]
  · subst l
    simp [tilted, hk, Ne.symm hk, real_inner_smul_right, inner_add_right, ax_inner,
      above_ne, (above_inj i).eq_iff]
  · simp [tilted, hk, hl, ax_inner, (above_inj i).eq_iff]

theorem diff_projection_measure {m : ℕ} (i : Fin (m+1)) (j : Fin m) :
    projectionVolume (simplex (m+1)) (diffDir i (i.succAbove j)) =
      (Measure.euclideanHausdorffMeasure m
        (diagScale j (Real.sqrt 2)⁻¹ '' simplex m)).toReal := by
  let u := diffDir i (i.succAbove j)
  let A := diagScale j (Real.sqrt 2)⁻¹
  let F := (synthesis (tilted i j)).comp A
  have hij := Ne.symm (above_ne i j)
  have hf (k : Fin m) : F (ax k) = project u (ax (i.succAbove k)) := by
    change synthesis (tilted i j) (diagScale j (Real.sqrt 2)⁻¹ (ax k)) =
      project (diffDir i (i.succAbove j)) (ax (i.succAbove k))
    rw [diagScale, synthesis_ax, map_smul, synthesis_ax, project_diff_ax hij]
    by_cases h : k = j
    · subst k
      simp [tilted, smul_smul, invsqrt_mul]
    · simp [tilted, h, above_ne, (above_inj i).eq_iff]
  have hi : F (ax j) = project u (ax i) := by
    rw [hf]
    simp [u, project_diff_ax hij]
  have he := projected_from_columns i u F hf (Or.inr ⟨j,hi⟩)
  unfold projectionVolume
  rw [he]
  have him : F '' simplex m = synthesis (tilted i j) '' (A '' simplex m) :=
    (Set.image_image ..).symm
  rw [him, (synthesis_isometry _ (tilted_inner i j)).euclideanHausdorffMeasure_image]
  simp [A]

theorem diagScale_det {m : ℕ} (j : Fin m) (t : ℝ) :
    LinearMap.det (diagScale j t) = t := by
  let B := (EuclideanSpace.basisFun ℝ (Fin m)).toBasis
  let w : Fin m → ℝ := fun k => if k = j then t else 1
  have hb (k : Fin m) : B k = ax k := by simp [B, ax]
  have hc (k : Fin m) : diagScale j t (B k) = w k • B k := by
    simp [hb, diagScale, synthesis_ax, w]
  have hm : LinearMap.toMatrix B B (diagScale j t) = Matrix.diagonal w := by
    ext k l
    rw [LinearMap.toMatrix_apply, hc, map_smul, B.repr_self]
    by_cases h : k = l
    · subst l; simp
    · simp [Matrix.diagonal, Finsupp.single_apply, h, Ne.symm h]
  calc
    _ = (LinearMap.toMatrix B B (diagScale j t)).det :=
      (LinearMap.det_toMatrix B _).symm
    _ = t := by rw [hm, Matrix.det_diagonal]; simp [w]

theorem diff_projection_volume_of_normalization {m : ℕ}
    (hμ : Measure.euclideanHausdorffMeasure m = (volume : Measure (E m)))
    (i : Fin (m+1)) (j : Fin m) :
    projectionVolume (simplex (m+1)) (diffDir i (i.succAbove j)) =
      (Real.sqrt 2)⁻¹ * bodyVolume (simplex m) := by
  rw [diff_projection_measure, hμ, Measure.addHaar_image_linearMap, diagScale_det,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (by positivity)]
  rfl

example (m : ℕ) : Measure.euclideanHausdorffMeasure m = (volume : Measure (E m)) := by
  have h : Measure.euclideanHausdorffMeasure (Module.finrank ℝ (E m)) =
      (volume : Measure (E m)) := by first | exact? | symm; exact?
  simpa using h



end Problem
