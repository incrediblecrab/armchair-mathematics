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
    Submodule.starProjection_unit_singleton hu]

theorem ax_unit {d : ℕ} (i : Fin d) : ‖ax i‖ = 1 := by simp [ax]

theorem ax_inner {d : ℕ} (i j : Fin d) :
    ⟪ax i, ax j⟫ = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [ax, EuclideanSpace.inner_single_left,
    EuclideanSpace.single_apply, h, Ne.symm]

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

theorem project_diff_ax {d : ℕ} {i j : Fin d} (h : i ≠ j) (k : Fin d) :
    project (diffDir i j) (ax k) =
      if k = i ∨ k = j then (1/2 : ℝ) • (ax i + ax j) else ax k := by
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1/2 : ℝ) := by
    rw [← mul_inv_rev, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [project_unit_apply (diffDir_unit h)]
  by_cases hi : k = i
  · subst k
    simp [diffDir, real_inner_smul_left, inner_sub_left, ax_inner, h.symm,
      smul_smul, hs]
    module
  · by_cases hj : k = j
    · subst k
      simp [diffDir, real_inner_smul_left, inner_sub_left, ax_inner, h,
        smul_smul, hs]
      module
    · simp [diffDir, real_inner_smul_left, inner_sub_left, ax_inner, hi, hj, hi.symm, hj.symm]

theorem projected_simplex_list {d : ℕ} (u : E d) :
    project u '' simplex d =
      convexHull ℝ (insert 0 (range fun i : Fin d => project u (ax i))) := by
  unfold simplex
  rw [show (⇑(project u)) = ⇑(project u).toLinearMap from rfl,
    LinearMap.image_convexHull, Set.image_insert_eq, map_zero, ← Set.range_comp]
  rfl

def qval {d : ℕ} (x : Fin d → ℝ) : Option (Fin d) → ℝ
  | none => 0
  | some i => x i

theorem qval_add {d : ℕ} (x y : Fin d → ℝ) (i) :
    qval (x+y) i = qval x i + qval y i := by cases i <;> simp [qval]
theorem qval_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) (i) :
    qval (c • x) i = c • qval x i := by cases i <;> simp [qval]

noncomputable def rebase {d : ℕ} (i : Option (Fin d)) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x j := qval x (Equiv.swap none i (some j)) - qval x i
  map_add' x y := by ext j; simp [qval_add]; ring
  map_smul' c x := by ext j; simp [qval_smul, smul_sub]

theorem rebase_val {d : ℕ} (i a : Option (Fin d)) (x : Fin d → ℝ) :
    qval (rebase i x) a = qval x (Equiv.swap none i a) - qval x i := by
  cases a with
  | none => simp [qval]
  | some j => rfl

theorem rebase_twice {d : ℕ} (i : Option (Fin d)) (x : Fin d → ℝ) :
    rebase i (rebase i x) = x := by
  ext j
  change qval (rebase i x) (Equiv.swap none i (some j)) - qval (rebase i x) i = x j
  simp [rebase_val, qval]

theorem rebase_abs_det {d : ℕ} (i : Option (Fin d)) :
    |LinearMap.det (rebase i)| = 1 := by
  have hc : (rebase i).comp (rebase i) = LinearMap.id := by
    ext x : 1
    exact rebase_twice i x
  have he := congrArg LinearMap.det hc
  rw [LinearMap.det_comp, LinearMap.det_id] at he
  nlinarith [sq_abs (LinearMap.det (rebase i)), abs_nonneg (LinearMap.det (rebase i))]

#check Finset.exists_min_image
#check Real.volume_pi_Ioo
#check MeasureTheory.Measure.pi_pi
#check Equiv.swap_apply_of_ne_of_ne
#check EuclideanSpace.volume_stdSimplex
#check MeasureTheory.Measure.euclideanHausdorffMeasure_eq_volume
#check EuclideanSpace.volume_convexHull_basis



end Problem
