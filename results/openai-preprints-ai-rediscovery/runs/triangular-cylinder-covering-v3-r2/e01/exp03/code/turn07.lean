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


theorem fiber_projection_continuous (u : Space) : Continuous (projection u) := by
  unfold projection
  fun_prop

theorem fiber_carrier_iff (c : Cylinder) (z : Space) :
    z ∈ c.carrier ↔ projection c.axis z ∈ c.base := by
  constructor
  · rintro ⟨b, hb, r, rfl⟩
    simpa [projection, inner_add_right, inner_smul_right, c.perpendicular b hb,
      real_inner_self_eq_norm_sq, c.unit_axis] using hb
  · intro h
    refine ⟨projection c.axis z, h, inner ℝ c.axis z, ?_⟩
    simp [projection]

noncomputable def Cylinder.fiberTrim (c : Cylinder) (K : Set Space) (hK : IsCompact K) :
    Cylinder where
  axis := c.axis
  base := c.base ∩ projection c.axis '' K
  unit_axis := c.unit_axis
  perpendicular := fun z hz => c.perpendicular z hz.1
  measurable := c.measurable.inter (hK.image (fiber_projection_continuous c.axis)).measurableSet
  finite_area := ne_top_of_le_ne_top c.finite_area (measure_mono inter_subset_left)

theorem fiber_trim_reduction {K : Set Space} (hK : IsCompact K)
    {m : ℕ} (c : Fin m → Cylinder) :
    (Covers K (fun i => (c i).fiberTrim K hK) ↔ Covers K c) ∧
    totalArea (fun i => (c i).fiberTrim K hK) ≤ totalArea c := by
  constructor
  · constructor
    · intro h z hz
      obtain ⟨i, hi⟩ := h z hz
      exact ⟨i, (fiber_carrier_iff _ _).mpr ((fiber_carrier_iff _ _).mp hi).1⟩
    · intro h z hz
      obtain ⟨i, hi⟩ := h z hz
      exact ⟨i, (fiber_carrier_iff _ _).mpr
        ⟨(fiber_carrier_iff _ _).mp hi, z, hz, rfl⟩⟩
  · apply Finset.sum_le_sum
    intro i _
    exact ENNReal.toReal_mono (c i).finite_area (measure_mono inter_subset_left)

theorem fiber_parallel_merge (c d : Cylinder)
    (h : d.axis = c.axis ∨ d.axis = -c.axis) :
    ∃ e : Cylinder, e.axis = c.axis ∧ e.base = c.base ∪ d.base ∧
      e.carrier = c.carrier ∪ d.carrier ∧ area e.base ≤ area c.base + area d.base := by
  have hp (z : Space) : projection d.axis z = projection c.axis z := by
    rcases h with hp | hp <;> simp [hp, projection, inner_neg_left]
  have hfin := ENNReal.add_ne_top.mpr ⟨c.finite_area, d.finite_area⟩
  let e : Cylinder := {
    axis := c.axis
    base := c.base ∪ d.base
    unit_axis := c.unit_axis
    perpendicular := by
      intro z hz
      rcases hz with hz | hz
      · exact c.perpendicular z hz
      · rcases h with h | h <;> simpa [h, inner_neg_left] using d.perpendicular z hz
    measurable := c.measurable.union d.measurable
    finite_area := ne_top_of_le_ne_top hfin (measure_union_le _ _) }
  refine ⟨e, rfl, rfl, ?_, ?_⟩
  · ext z
    simp only [Set.mem_union, fiber_carrier_iff, hp]
    rfl
  · unfold area
    rw [← ENNReal.toReal_add c.finite_area d.finite_area]
    exact ENNReal.toReal_mono hfin (measure_union_le _ _)

def fiberLevel (K : Set Space) (u : Space) (t : ℝ) : Set Space :=
  projection u '' (K ∩ (fun z => z + t • u) ⁻¹' K)

theorem fiberLevel_zero (K : Set Space) (u : Space) :
    fiberLevel K u 0 = projection u '' K := by simp [fiberLevel]

theorem fiberLevel_compact {K : Set Space} (hK : IsCompact K) (u : Space) (t : ℝ) :
    IsCompact (fiberLevel K u t) := by
  apply IsCompact.image _ (fiber_projection_continuous u)
  exact hK.inter_right (hK.isClosed.preimage (by fun_prop))

theorem fiberLevel_mix {K : Set Space} (hK : Convex ℝ K) (u : Space)
    {s t a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {x y : Space} (hx : x ∈ fiberLevel K u s) (hy : y ∈ fiberLevel K u t) :
    a • x + b • y ∈ fiberLevel K u (a * s + b * t) := by
  obtain ⟨z, ⟨hz, hz'⟩, rfl⟩ := hx
  obtain ⟨w, ⟨hw, hw'⟩, rfl⟩ := hy
  refine ⟨a • z + b • w, ⟨hK hz hw ha hb hab, ?_⟩, ?_⟩
  · change a • z + b • w + (a * s + b * t) • u ∈ K
    have he : a • z + b • w + (a * s + b * t) • u =
        a • (z + s • u) + b • (w + t • u) := by module
    rw [he]
    exact hK (show z + s • u ∈ K from hz') (show w + t • u ∈ K from hw') ha hb hab
  · simp only [projection, inner_add_right, inner_smul_right]
    module



end Problem
