import Mathlib

open Set MeasureTheory

namespace Problem

abbrev Space := EuclideanSpace ℝ (Fin 3)

def IsConvexBody (K : Set Space) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

noncomputable def projection (u z : Space) : Space := z - (inner ℝ u z) • u

noncomputable def area (B : Set Space) : ℝ := (Measure.euclideanHausdorffMeasure 2 B).toReal

noncomputable def shadowArea (K : Set Space) (u : Space) : ℝ := area (projection u '' K)

noncomputable def minShadowArea (K : Set Space) : ℝ :=
  sInf {a : ℝ | ∃ u : Space, ‖u‖ = 1 ∧ a = shadowArea K u}

structure Cylinder where
  axis : Space
  base : Set Space
  unit_axis : ‖axis‖ = 1
  perpendicular : ∀ z ∈ base, inner ℝ axis z = 0
  measurable : MeasurableSet base
  finite_area : Measure.euclideanHausdorffMeasure 2 base ≠ ⊤

def Cylinder.carrier (c : Cylinder) : Set Space :=
  {z | ∃ b ∈ c.base, ∃ r : ℝ, z = b + r • c.axis}

def Covers (K : Set Space) {m : ℕ} (c : Fin m → Cylinder) : Prop :=
  ∀ z ∈ K, ∃ i : Fin m, z ∈ (c i).carrier

noncomputable def totalArea {m : ℕ} (c : Fin m → Cylinder) : ℝ :=
  ∑ i : Fin m, area (c i).base

def P : Prop :=
  ∀ K : Set Space, IsConvexBody K → ∀ (m : ℕ) (c : Fin m → Cylinder),
    Covers K c → minShadowArea K / 2 ≤ totalArea c


private theorem para_gram_form (T : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    star v ⬝ᵥ (T.transpose * T).mulVec v = ∑ i, (T.mulVec v i)^2 := by
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem para_normalized_shadow_sq (T S : Matrix (Fin 3) (Fin 3) ℝ)
    (hcert : ((4 : ℝ) • S.adjugate - (3 : ℝ) • (T.transpose * T)).PosDef)
    (v : Fin 3 → ℝ) (hu : ∑ i, (T.mulVec v i)^2 = 1) :
    3 < 4 * (star v ⬝ᵥ S.adjugate.mulVec v) := by
  have hg := (para_gram_form T v).trans hu
  have hv : v ≠ 0 := by
    intro he
    subst v
    simp at hg
  have hlin (M N : Matrix (Fin 3) (Fin 3) ℝ) :
      star v ⬝ᵥ ((4 : ℝ) • M - (3 : ℝ) • N).mulVec v =
      4 * (star v ⬝ᵥ M.mulVec v) - 3 * (star v ⬝ᵥ N.mulVec v) := by
    simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sub_apply,
      Fin.sum_univ_succ] <;> ring
  have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hcert).2 hv
  rw [hlin, hg] at hp
  linarith

private theorem para_cube_shadow_lower (col : Fin 3 → Space)
    (hc : ∀ i, ‖col i‖ ≤ 1) (v : Fin 3 → ℝ) (hu : ‖∑ i, v i • col i‖ = 1) :
    1 ≤ ∑ i, |v i| := by
  calc
    1 = ‖∑ i, v i • col i‖ := hu.symm
    _ ≤ ∑ i, ‖v i • col i‖ := norm_sum_le _ _
    _ ≤ ∑ i, |v i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      simpa using mul_le_mul_of_nonneg_left (hc i) (abs_nonneg (v i))

private theorem para_carrier_preimage (c : Cylinder) :
    c.carrier = projection c.axis ⁻¹' c.base := by
  ext z
  constructor
  · rintro ⟨b, hb, r, rfl⟩
    change b + r • c.axis - (inner ℝ c.axis (b + r • c.axis)) • c.axis ∈ c.base
    simpa [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      c.perpendicular b hb, c.unit_axis] using hb
  · intro hz
    exact ⟨projection c.axis z, hz, inner ℝ c.axis z, by simp [projection]⟩

private theorem para_measure_cover (μ : Measure Space) (E K : Set Space) (hEK : E ⊆ K)
    {m : ℕ} (c : Fin m → Cylinder) (hcover : Covers K c)
    (hmarg : ∀ i, μ (projection (c i).axis ⁻¹' (c i).base) ≤
      Measure.euclideanHausdorffMeasure 2 (c i).base) :
    (μ E).toReal ≤ totalArea c := by
  have hcov : E ⊆ ⋃ i, (c i).carrier :=
    fun z hz => Set.mem_iUnion.mpr (hcover z (hEK hz))
  have hub : μ E ≤ ∑ i, Measure.euclideanHausdorffMeasure 2 (c i).base := calc
    μ E ≤ μ (⋃ i, (c i).carrier) := measure_mono hcov
    _ ≤ ∑' i, μ (c i).carrier := measure_iUnion_le _
    _ = ∑ i, μ (c i).carrier := tsum_fintype _
    _ ≤ _ := Finset.sum_le_sum (fun i _ => by
      rw [para_carrier_preimage]
      exact hmarg i)
  have hf (i : Fin m) (_ : i ∈ (Finset.univ : Finset (Fin m))) :
      Measure.euclideanHausdorffMeasure 2 (c i).base ≠ ⊤ := (c i).finite_area
  have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hf) hub
  rw [ENNReal.toReal_sum hf] at hr
  exact hr



end Problem
