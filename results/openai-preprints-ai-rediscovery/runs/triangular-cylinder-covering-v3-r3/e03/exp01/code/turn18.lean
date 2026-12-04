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


-- from e01/library/l00
open Set Filter MeasureTheory Real intervalIntegral in
lemma crossing_section_profile_integral (miss : ℝ → ENNReal)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1/2))
    (hprofile : ∀ s ∈ Icc (1/2-r) (1/2+r),
      ENNReal.ofReal (r^2 - (s-1/2)^2) ≤ miss s) :
    ENNReal.ofReal (4/3 * r^3) ≤ ∫⁻ s in Ioc (1/2-r) (1/2+r), miss s := by
  let a : ℝ := 1/2-r
  let b : ℝ := 1/2+r
  have hab : a ≤ b := by dsimp only [a,b]; linarith [hr.1]
  have hi : IntervalIntegrable (fun s : ℝ => r^2 - (s-1/2)^2) volume a b :=
    (show Continuous (fun s : ℝ => r^2 - (s-1/2)^2) by fun_prop).intervalIntegrable a b
  have hval : (∫ s in a..b, r^2 - (s-1/2)^2) = 4/3*r^3 := by
    have hi₀ : IntervalIntegrable (fun _ : ℝ => r^2-1/4) volume a b :=
      continuous_const.intervalIntegrable a b
    have hi₁ : IntervalIntegrable (fun s : ℝ => s) volume a b :=
      continuous_id.intervalIntegrable a b
    have hi₂ : IntervalIntegrable (fun s : ℝ => s^2) volume a b :=
      (show Continuous (fun s : ℝ => s^2) by fun_prop).intervalIntegrable a b
    have hi₃ : IntervalIntegrable (fun s : ℝ => s-s^2) volume a b := hi₁.sub hi₂
    calc
      _ = ∫ s in a..b, (r^2-1/4) + (s-s^2) := by
        apply intervalIntegral.integral_congr
        intro s _
        ring
      _ = 4/3*r^3 := by
        rw [intervalIntegral.integral_add hi₀ hi₃, intervalIntegral.integral_sub hi₁ hi₂,
          intervalIntegral.integral_const, integral_id, integral_pow]
        simp only [smul_eq_mul, a, b]
        ring
  have hmem : ∀ᵐ s ∂(volume.restrict (Ioc a b)), s ∈ Ioc a b :=
    ae_restrict_mem measurableSet_Ioc
  have hpos : ∀ᵐ s ∂(volume.restrict (Ioc a b)), 0 ≤ r^2 - (s-1/2)^2 := by
    filter_upwards [hmem] with s hs
    change 1/2-r < s ∧ s ≤ 1/2+r at hs
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.1.le) (sub_nonneg.mpr hs.2)]
  have hion : IntegrableOn (fun s : ℝ => r^2 - (s-1/2)^2) (Ioc a b) volume := by
    first | exact hi.1 | exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi
  change ENNReal.ofReal (4/3 * r^3) ≤ ∫⁻ s in Ioc a b, miss s
  rw [← hval, intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal hion hpos]
  apply lintegral_mono_ae
  filter_upwards [hmem] with s hs
  exact hprofile s ⟨hs.1.le, hs.2⟩

-- Normalize an oblique plane chart by its own Haar measure. Its scale
-- need not be computed if both the cell and the tetrahedron use it.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure.euclideanHausdorffMeasure (Module.finrank ℝ E) = (volume : Measure E) := by
  exact?

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : E →ₗᵢ[ℝ] Space) (S : Set E) :
    Measure.euclideanHausdorffMeasure 2 (e '' S) =
      Measure.euclideanHausdorffMeasure 2 S :=
  e.isometry.euclideanHausdorffMeasure_image S

example (μ : Measure (ℝ × ℝ)) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ μ = c • volume := by
  exact?

#check MeasureTheory.Measure.isAddHaarMeasure_map
#check MeasureTheory.Measure.IsAddHaarMeasure.map
#check MeasureTheory.Measure.addHaarScalarFactor
#check MeasureTheory.Measure.addHaarMeasure_unique
#check MeasureTheory.Measure.isAddLeftInvariant_eq_smul
#check MeasureTheory.Measure.addHaarMeasure_unique_of_isAddHaarMeasure
#check ContinuousLinearEquiv.toHomeomorph
#check MeasureTheory.Measure.map_apply_of_injective
#check MeasureTheory.Measure.map_apply
#check MeasurableEquiv.map_apply
#check MeasureTheory.Measure.volume_eq_prod

-- Abstract last step: different test directions and even different
-- height-coordinate charts can be used on each cell, provided the chart
-- weights are expressed in the *same* normalized seam quotient measure.
lemma fan_excludes_under_chart_laws {m : ℕ} (K : Set Space) (c : Fin m → Cylinder)
    (shadow medial cell : Fin m → ℝ)
    (hs : ∀ i, shadow i = shadowArea K (c i).axis)
    (hm : ∀ i, 0 ≤ medial i)
    (hmedial : 1/2 ≤ ∑ i, medial i)
    (hchart : ∀ i, medial i * shadow i ≤ cell i)
    (hbase : ∀ i, cell i ≤ area (c i).base) :
    minShadowArea K / 2 ≤ totalArea c := by
  have hn : ∀ u, 0 ≤ shadowArea K u := fun _ => ENNReal.toReal_nonneg
  have hl (i : Fin m) : minShadowArea K ≤ shadow i := by
    apply csInf_le
    · exact ⟨0,fun _ ⟨u,_,h⟩ => h ▸ hn u⟩
    · exact ⟨(c i).axis,(c i).unit_axis,hs i⟩
  have hne : Nonempty (Fin m) := by
    by_contra hn'
    letI : IsEmpty (Fin m) := ⟨fun i => hn' ⟨i⟩⟩
    simp at hmedial
    linarith
  obtain ⟨j⟩ := hne
  have hmin : 0 ≤ minShadowArea K := by
    apply le_csInf
    · exact ⟨_,(c j).axis,(c j).unit_axis,rfl⟩
    · exact fun _ ⟨u,_,h⟩ => h ▸ hn u
  calc
    _ = (1/2)*minShadowArea K := by ring
    _ ≤ (∑ i, medial i)*minShadowArea K := mul_le_mul_of_nonneg_right hmedial hmin
    _ = ∑ i, medial i * minShadowArea K := Finset.sum_mul
    _ ≤ totalArea c := Finset.sum_le_sum fun i _ =>
      ((mul_le_mul_of_nonneg_left (hl i) (hm i)).trans (hchart i)).trans (hbase i)



end Problem
