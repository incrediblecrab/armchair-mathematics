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


abbrev SectionParam := EuclideanSpace ℝ (Fin 2)

noncomputable def sectionProj (u : Space) : Space →ₗ[ℝ] Space where
  toFun := projection u
  map_add' x y := by
    simp only [projection, inner_add_right, add_smul]
    abel
  map_smul' r x := by
    simp [projection, real_inner_smul_right, smul_sub, smul_smul]

theorem sectionProj_carrier (c : Cylinder) {z : Space} (hz : z ∈ c.carrier) :
    sectionProj c.axis z ∈ c.base := by
  obtain ⟨b, hb, r, rfl⟩ := hz
  simpa [sectionProj, projection, inner_add_right, real_inner_smul_right,
    c.perpendicular b hb, real_inner_self_eq_norm_sq, c.unit_axis] using hb

theorem section_affine_scale (F : SectionParam →ᵃ[ℝ] Space)
    (hinj : Function.Injective F.linear) :
    ∃ j : ℝ, 0 ≤ j ∧ ∀ S : Set SectionParam,
      Measure.euclideanHausdorffMeasure 2 (F '' S) = ENNReal.ofReal j * volume S := by
  let L := F.linear
  let e : SectionParam ≃ₗᵢ[ℝ] L.range :=
    (stdOrthonormalBasis ℝ SectionParam).equiv (stdOrthonormalBasis ℝ L.range)
      (finCongr (LinearEquiv.ofInjective L hinj).finrank_eq)
  let g : SectionParam →ₗ[ℝ] SectionParam :=
    e.symm.toLinearEquiv.toLinearMap.comp L.rangeRestrict
  let h : SectionParam → Space := fun x => F 0 + (e x : Space)
  have hi : Isometry h := by
    intro x y
    simp [h]
  have hcomp : (F : SectionParam → Space) = h ∘ g := by
    funext x
    have hx := F.map_vadd (0 : SectionParam) x
    simpa [h, g, L, vadd_eq_add, add_comm] using hx
  refine ⟨|LinearMap.det g|, abs_nonneg _, fun S => ?_⟩
  rw [hcomp, Set.image_comp, hi.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2,
    Measure.addHaar_image_linearMap]

#check ENNReal.toReal_add
#check ENNReal.toReal_mono
#check ENNReal.sum_ne_top
#check ENNReal.mul_ne_top
#check AffineMap.comp_apply
#check IsCompact.measure_ne_top
#check ENNReal.toReal_pos



end Problem
