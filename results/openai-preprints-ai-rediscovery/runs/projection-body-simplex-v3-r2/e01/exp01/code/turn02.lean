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


open scoped BigOperators

noncomputable def bgMap {d : ℕ} {ι : Type*} [Fintype ι] (v : ι → E d) :
    (ι → ℝ) →ₗ[ℝ] E d where
  toFun t := ∑ e, t e • v e
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, smul_smul]

def bgCube (ι : Type*) : Set (ι → ℝ) :=
  Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ))

noncomputable def bgZ {d : ℕ} {ι : Type*} [Fintype ι] (v : ι → E d) : Set (E d) :=
  bgMap v '' bgCube ι

theorem bgZ_compact {d : ℕ} {ι : Type*} [Fintype ι] (v : ι → E d) :
    IsCompact (bgZ v) := by
  have hc : IsCompact (bgCube ι) := by
    first
    | exact isCompact_Icc
    | simpa [bgCube, Set.Icc, Pi.le_def, forall_and] using
        (isCompact_pi_infinite (fun _ : ι => (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1))))
  exact hc.image (bgMap v).continuous_of_finiteDimensional

theorem bgZ_convex {d : ℕ} {ι : Type*} [Fintype ι] (v : ι → E d) :
    Convex ℝ (bgZ v) :=
  (convex_Icc (𝕜 := ℝ) _ _).linear_image (bgMap v)

theorem bgMap_inner {d : ℕ} {ι : Type*} [Fintype ι] (v : ι → E d)
    (u : E d) (t : ι → ℝ) :
    ⟪u, bgMap v t⟫ = ∑ e, t e * ⟪u, v e⟫ := by
  change ⟪u, ∑ e, t e • v e⟫ = _
  simp [inner_sum, real_inner_smul_right]

theorem bgZ_le {d : ℕ} {ι : Type*} [Fintype ι] (v : ι → E d)
    (u : E d) {x : E d} (hx : x ∈ bgZ v) :
    ⟪u, x⟫ ≤ ∑ e, |⟪u, v e⟫| := by
  obtain ⟨t, ht, rfl⟩ := hx
  rw [bgMap_inner]
  apply Finset.sum_le_sum
  intro e _
  calc
    t e * ⟪u, v e⟫ ≤ |t e * ⟪u, v e⟫| := le_abs_self _
    _ = |t e| * |⟪u, v e⟫| := abs_mul _ _
    _ ≤ 1 * |⟪u, v e⟫| :=
      mul_le_mul_of_nonneg_right (abs_le.mpr ⟨ht.1 e, ht.2 e⟩) (abs_nonneg _)
    _ = _ := one_mul _

theorem bgZ_attain {d : ℕ} {ι : Type*} [Fintype ι] (v : ι → E d)
    (u : E d) : ∃ y ∈ bgZ v, ⟪u, y⟫ = ∑ e, |⟪u, v e⟫| := by
  classical
  let t (e : ι) : ℝ := if 0 ≤ ⟪u, v e⟫ then 1 else -1
  refine ⟨bgMap v t, ⟨t, ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · intro e
    dsimp [t]
    split <;> norm_num
  · intro e
    dsimp [t]
    split <;> norm_num
  · rw [bgMap_inner]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : 0 ≤ ⟪u, v e⟫
    · simp [t, h, abs_of_nonneg h]
    · simp [t, h, abs_of_neg (lt_of_not_ge h)]

theorem bg_mem_of_unit {d : ℕ} {Z : Set (E d)} (hc : Convex ℝ Z) (hz : IsClosed Z)
    (hne : Z.Nonempty) {x : E d}
    (h : ∀ u : E d, ‖u‖ = 1 → ∃ y ∈ Z, ⟪u, x⟫ ≤ ⟪u, y⟫) : x ∈ Z := by
  by_contra hx
  obtain ⟨f, a, hZ, hX⟩ := geometric_hahn_banach_closed_point hc hz hx
  let p := (InnerProductSpace.toDual ℝ (E d)).symm f
  have hp (z : E d) : ⟪p, z⟫ = f z := InnerProductSpace.toDual_symm_apply
  have hp0 : p ≠ 0 := by
    intro he
    obtain ⟨y, hy⟩ := hne
    have hfy := hp y
    have hfx := hp x
    rw [he, zero_inner] at hfy hfx
    linarith [hZ y hy]
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hu : ‖‖p‖⁻¹ • p‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  obtain ⟨y, hy, hxy⟩ := h _ hu
  rw [real_inner_smul_left, real_inner_smul_left, hp, hp] at hxy
  have := (mul_le_mul_iff_right₀ (inv_pos.mpr hn)).mp hxy
  linarith [hZ y hy]

theorem bg_projectionBody_eq {d : ℕ} {ι : Type*} [Fintype ι] (K : Set (E d)) (v : ι → E d)
    (hs : ∀ u : E d, ‖u‖ = 1 → projectionVolume K u = ∑ e, |⟪u, v e⟫|) :
    projectionBody K = bgZ v := by
  ext x
  constructor
  · intro hx
    obtain ⟨y₀, hy₀, -⟩ := bgZ_attain v 0
    apply bg_mem_of_unit (bgZ_convex v) (bgZ_compact v).isClosed ⟨y₀, hy₀⟩
    intro u hu
    obtain ⟨y, hy, he⟩ := bgZ_attain v u
    exact ⟨y, hy, he.symm ▸ (hs u hu ▸ hx u hu)⟩
  · intro hx u hu
    rw [hs u hu]
    exact bgZ_le v u hx



end Problem
