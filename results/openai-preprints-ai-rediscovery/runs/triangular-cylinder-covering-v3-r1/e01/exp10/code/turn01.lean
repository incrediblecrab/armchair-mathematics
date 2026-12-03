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


def RoundBase (c : Cylinder) : Prop :=
  ∃ x : Space, inner ℝ c.axis x = 0 ∧ ∃ r : ℝ, 0 < r ∧
    c.base = {z : Space | inner ℝ c.axis z = 0} ∩ Metric.ball x r

theorem tube_axis_self (c : Cylinder) : inner ℝ c.axis c.axis = 1 := by
  rw [real_inner_self_eq_norm_sq, c.unit_axis]
  norm_num

theorem tube_projection_perp (c : Cylinder) (z : Space) :
    inner ℝ c.axis (projection c.axis z) = 0 := by
  simp [projection, inner_sub_right, real_inner_smul_right, tube_axis_self]

theorem tube_carrier_iff (c : Cylinder) (z : Space) :
    z ∈ c.carrier ↔ projection c.axis z ∈ c.base := by
  constructor
  · rintro ⟨b, hb, r, rfl⟩
    simpa [projection, inner_add_right, real_inner_smul_right,
      c.perpendicular b hb, tube_axis_self] using hb
  · intro h
    exact ⟨projection c.axis z, h, inner ℝ c.axis z, by simp [projection]⟩

theorem round_carrier_open (c : Cylinder) (hc : RoundBase c) :
    IsOpen c.carrier := by
  obtain ⟨x, _, r, _, hbase⟩ := hc
  have heq : c.carrier = projection c.axis ⁻¹' Metric.ball x r := by
    ext z
    rw [tube_carrier_iff, hbase]
    exact and_iff_right (tube_projection_perp c z)
  rw [heq]
  apply Metric.isOpen_ball.preimage
  unfold projection
  fun_prop

#check IsCompact.elim_finite_subcover
#check Finset.equivFin
#check Equiv.sum_comp
#check Finset.sum_fiberwise
#check Finset.sum_le_tsum
#check VitaliFamily.exists_disjoint_covering_ae
#check Besicovitch.exists_disjoint_closedBall_covering_ae
#check Measure.euclideanHausdorffMeasure



end Problem
