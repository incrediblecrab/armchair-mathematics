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
    exact e.isometry x y
  have hj (x : SectionParam) : e (g x) = L.rangeRestrict x := e.apply_symm_apply _
  have hcomp : (F : SectionParam → Space) = h ∘ g := by
    funext x
    calc
      F x = F.linear x + F 0 := by
        simpa only [vadd_eq_add, add_zero] using F.map_vadd (0 : SectionParam) x
      _ = F 0 + F.linear x := add_comm _ _
      _ = (h ∘ g) x := congrArg (fun y : L.range => F 0 + (y : Space)) (hj x).symm
  refine ⟨|LinearMap.det g|, abs_nonneg _, fun S => ?_⟩
  rw [hcomp, Set.image_comp, hi.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2,
    Measure.addHaar_image_linearMap]

noncomputable def sectionShadow (u : Space) (F : SectionParam →ᵃ[ℝ] Space) :
    SectionParam →ᵃ[ℝ] Space := (sectionProj u).toAffineMap.comp F

theorem section_cover_fractions {K : Set Space} {m : ℕ} (c : Fin m → Cylinder)
    (hc : Covers K c) (F : SectionParam →ᵃ[ℝ] Space) (D : Set SectionParam)
    (hD : 0 < (volume D).toReal) (hK : ∀ x ∈ D, F x ∈ K)
    (htr : ∀ i, Function.Injective (sectionShadow (c i).axis F).linear)
    (hpos : ∀ i, 0 < area (sectionShadow (c i).axis F '' D)) :
    1 ≤ ∑ i, area (c i).base / area (sectionShadow (c i).axis F '' D) := by
  classical
  have hDf : volume D ≠ ⊤ := by
    intro h
    simp [h] at hD
  let S (i : Fin m) : Set SectionParam := {x | x ∈ D ∧ F x ∈ (c i).carrier}
  have hSf (i) : volume (S i) ≠ ⊤ :=
    ne_top_of_le_ne_top hDf (measure_mono fun _ hx => hx.1)
  have hcov : D ⊆ ⋃ i, S i := by
    intro x hx
    obtain ⟨i, hi⟩ := hc (F x) (hK x hx)
    exact Set.mem_iUnion.mpr ⟨i, hx, hi⟩
  have hm : (volume D).toReal ≤ ∑ i, (volume (S i)).toReal := by
    rw [← ENNReal.toReal_sum (fun i _ => hSf i)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => hSf i)
      ((measure_mono hcov).trans (measure_iUnion_fintype_le volume S))
  have hi (i : Fin m) : (volume (S i)).toReal ≤
      (area (c i).base / area (sectionShadow (c i).axis F '' D)) * (volume D).toReal := by
    let G := sectionShadow (c i).axis F
    change _ ≤ (area (c i).base / area (G '' D)) * (volume D).toReal
    obtain ⟨j, hj, hscale⟩ := section_affine_scale G (htr i)
    have hreal (X : Set SectionParam) : area (G '' X) = j * (volume X).toReal := by
      rw [area, hscale, ENNReal.toReal_mul, ENNReal.toReal_ofReal hj]
    have hsub : G '' S i ⊆ (c i).base := by
      rintro _ ⟨x, hx, rfl⟩
      exact sectionProj_carrier (c i) hx.2
    have hb : j * (volume (S i)).toReal ≤ area (c i).base := by
      rw [← hreal]
      exact ENNReal.toReal_mono (c i).finite_area (measure_mono hsub)
    calc
      _ ≤ (area (c i).base * (volume D).toReal) / area (G '' D) := by
        apply (le_div_iff₀ (hpos i)).2
        rw [hreal D]
        calc
          _ = (j * (volume (S i)).toReal) * (volume D).toReal := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hb ENNReal.toReal_nonneg
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ hD
  rw [one_mul, Finset.sum_mul]
  exact hm.trans (Finset.sum_le_sum fun i _ => hi i)

-- The two face sections perpendicular to (1,1,-1) and (1,-1,-1)
-- for axes e₁, (4,8,1)/9, (4,-8,1)/9.
theorem face_pair_cost_bound (a b c : ℝ) (ha : 0 ≤ a)
    (hp : 1 ≤ a/2 + b/(22/9) + c/(10/9))
    (hm : 1 ≤ a/2 + b/(10/9) + c/(22/9)) :
    55/36 ≤ a+b+c := by
  linarith

theorem face_pair_above_half : Real.sqrt 2 < (55/36 : ℝ) := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith [sq_nonneg (Real.sqrt 2 - 55/36), Real.sqrt_nonneg 2,
    mul_self_nonneg (Real.sqrt 2 + 55/36)]

-- For all six edge axes, normalize and sort the absolute normal coordinates
-- as (1,x,y). Transversality means 0 ≤ y < x < 1.
noncomputable def sixEdgeInv (x y : ℝ) : ℝ :=
  1/(1+x) + 1/(1-x) + 1/(1+y) + 1/(1-y) + 1/(x+y) + 1/(x-y)

private theorem reciprocal_tangent (d k : ℝ) (hd : 0 < d) :
    2*k - k^2*d ≤ 1/d := by
  apply (le_div_iff₀ hd).2
  nlinarith only [sq_nonneg (k*d - 1)]

theorem sixEdgeInv_lower (x y : ℝ) (hy : 0 ≤ y) (hxy : y < x) (hx : x < 1) :
    42/5 ≤ sixEdgeInv x y := by
  unfold sixEdgeInv
  linarith only [
    reciprocal_tangent (1+x) (4/5) (by linarith),
    reciprocal_tangent (1-x) (12/5) (by linarith),
    reciprocal_tangent (1+y) 1 (by linarith),
    reciprocal_tangent (1-y) 1 (by linarith),
    reciprocal_tangent (x+y) (8/5) (by linarith),
    reciprocal_tangent (x-y) (8/5) (by linarith)]

private theorem reciprocal_pair (a b : ℝ) (hb : 0 ≤ b) (hab : b < a) :
    2/a ≤ 1/(a+b) + 1/(a-b) := by
  have ha : 0 < a := by linarith
  calc
    2/a = (2*(1/a) - (1/a)^2*(a+b)) + (2*(1/a) - (1/a)^2*(a-b)) := by
      field_simp
      <;> ring
    _ ≤ _ := add_le_add (reciprocal_tangent _ _ (by linarith))
      (reciprocal_tangent _ _ (by linarith))

theorem sixEdgeInv_min_at_zero (x y : ℝ) (hy : 0 ≤ y) (hxy : y < x) (hx : x < 1) :
    sixEdgeInv x 0 ≤ sixEdgeInv x y := by
  unfold sixEdgeInv
  simp only [add_zero, sub_zero, div_one]
  linarith only [reciprocal_pair 1 y hy (by linarith), reciprocal_pair x y hy hxy]



end Problem
