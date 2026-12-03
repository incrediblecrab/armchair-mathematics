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

theorem project_diff_ax {d : ℕ} {i j : Fin d} (h : i ≠ j) (k : Fin d) :
    project (diffDir i j) (ax k) =
      if k = i ∨ k = j then (1/2 : ℝ) • (ax i + ax j) else ax k := by
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1/2 : ℝ) := by
    rw [← mul_inv_rev, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [project_unit_apply (diffDir_unit h)]
  simp only [diffDir, real_inner_smul_left, inner_sub_left, ax_inner, smul_smul]
  rw [mul_right_comm, hs]
  by_cases hi : k = i
  · subst k
    simp [h.symm] <;> module
  · by_cases hj : k = j
    · subst k
      simp [h] <;> module
    · simp [hi, hj, Ne.symm hi, Ne.symm hj]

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
  map_smul' c x := by ext j; simp [qval_smul]; ring

theorem rebase_val {d : ℕ} (i a : Option (Fin d)) (x : Fin d → ℝ) :
    qval (rebase i x) a = qval x (Equiv.swap none i a) - qval x i := by
  cases a with
  | none => simp [qval]
  | some j => rfl

theorem rebase_twice {d : ℕ} (i : Option (Fin d)) (x : Fin d → ℝ) :
    rebase i (rebase i x) = x := by
  funext j
  change qval (rebase i x) (Equiv.swap none i (some j)) - qval (rebase i x) i = x j
  rw [rebase_val, rebase_val]
  simp [qval] <;> ring

theorem rebase_abs_det {d : ℕ} (i : Option (Fin d)) :
    |LinearMap.det (rebase i)| = 1 := by
  have hc : (rebase i).comp (rebase i) = LinearMap.id :=
    LinearMap.ext fun x => rebase_twice i x
  have he := congrArg LinearMap.det hc
  rw [LinearMap.det_comp, LinearMap.det_id] at he
  nlinarith [sq_abs (LinearMap.det (rebase i)), abs_nonneg (LinearMap.det (rebase i))]

def ucube (d : ℕ) := Set.Icc (0 : Fin d → ℝ) 1
def ocube (d : ℕ) := Set.univ.pi fun _ : Fin d => Set.Ioo (0 : ℝ) 1
def qbody (d : ℕ) := {x : Fin d → ℝ | ∀ a b, qval x a - qval x b ≤ 1}

theorem ucube_bounds {d : ℕ} {y : Fin d → ℝ} (hy : y ∈ ucube d)
    (a : Option (Fin d)) : 0 ≤ qval y a ∧ qval y a ≤ 1 := by
  cases a with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some k => exact ⟨hy.1 k, hy.2 k⟩

theorem q_cover (d : ℕ) :
    qbody d = ⋃ i : Option (Fin d), rebase i '' ucube d := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, -, hmin⟩ := Finset.exists_min_image Finset.univ (qval x) Finset.univ_nonempty
    refine Set.mem_iUnion.mpr ⟨i, rebase i x, ⟨?_, ?_⟩, rebase_twice i x⟩
    · intro k
      exact sub_nonneg.mpr (hmin _ (Finset.mem_univ _))
    · intro k
      exact hx _ _
  · intro hx
    obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
    intro a b
    rw [rebase_val, rebase_val]
    linarith [(ucube_bounds hy (Equiv.swap none i a)).2,
      (ucube_bounds hy (Equiv.swap none i b)).1]

theorem ocube_min {d : ℕ} {i a : Option (Fin d)} (ha : a ≠ i)
    {x : Fin d → ℝ} (hx : x ∈ rebase i '' ocube d) : qval x i < qval x a := by
  obtain ⟨y, hy, rfl⟩ := hx
  have he : (Equiv.swap none i) i = none := by simp
  have hn : (Equiv.swap none i) a ≠ none := fun h =>
    ha ((Equiv.swap none i).injective (h.trans he.symm))
  rw [rebase_val, rebase_val, he]
  apply sub_lt_sub_right
  cases h' : (Equiv.swap none i) a with
  | none => exact (hn h').elim
  | some k => exact (hy k (Set.mem_univ _)).1

theorem ocube_meas {d : ℕ} (i : Option (Fin d)) :
    MeasurableSet (rebase i '' ocube d) := by
  have he : rebase i '' ocube d = rebase i ⁻¹' ocube d := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change rebase i (rebase i y) ∈ ocube d
      rwa [rebase_twice]
    · intro hx
      exact ⟨rebase i x, hx, rebase_twice i x⟩
  rw [he]
  apply MeasurableSet.preimage _ (rebase i).continuous_of_finiteDimensional.measurable
  exact MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ioo

theorem volume_qbody (d : ℕ) : volume (qbody d) = (d : ℝ≥0∞) + 1 := by
  have hclosed (i : Option (Fin d)) : volume (rebase i '' ucube d) = 1 := by
    simp [Measure.addHaar_image_linearMap, rebase_abs_det, ucube, Real.volume_Icc_pi]
  have hopen (i : Option (Fin d)) : volume (rebase i '' ocube d) = 1 := by
    rw [Measure.addHaar_image_linearMap, rebase_abs_det]
    have hv : volume (ocube d) = 1 := by
      unfold ocube
      rw [Real.volume_pi_Ioo (a := fun _ : Fin d => (0 : ℝ)) (b := fun _ => 1)]
      simp
    simp [hv]
  have hd : Pairwise fun i j : Option (Fin d) =>
      Disjoint (rebase i '' ocube d) (rebase j '' ocube d) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj =>
      (lt_asymm (ocube_min (Ne.symm hij) hi)) (ocube_min hij hj)
  rw [q_cover]
  apply le_antisymm
  · calc
      _ ≤ ∑' i : Option (Fin d), volume (rebase i '' ucube d) := measure_iUnion_le _
      _ = _ := by simp [hclosed, tsum_fintype]
  · calc
      _ = ∑' i : Option (Fin d), volume (rebase i '' ocube d) := by simp [hopen, tsum_fintype]
      _ = volume (⋃ i : Option (Fin d), rebase i '' ocube d) :=
        (measure_iUnion hd ocube_meas).symm
      _ ≤ _ := by
        apply measure_mono (Set.iUnion_mono fun i => Set.image_mono ?_)
        intro y hy
        exact ⟨fun k => (hy k (Set.mem_univ _)).1.le, fun k => (hy k (Set.mem_univ _)).2.le⟩



end Problem
