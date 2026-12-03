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


namespace Coplanar

def sectionAt (K : Set Space) (n : Space) (t : ℝ) : Set Space :=
  K ∩ {x | inner ℝ n x = t}

def gaps (S : Set Space) (v : Space) : Set ℝ :=
  (fun p : Space × Space => inner ℝ v p.1 - inner ℝ v p.2) '' (S ×ˢ S)

noncomputable def width (S : Set Space) (v : Space) : ℝ :=
  sSup (gaps S v)

theorem compact_sectionAt {K : Set Space} (hK : IsCompact K) (n : Space) (t : ℝ) :
    IsCompact (sectionAt K n t) := by
  apply hK.inter_right
  exact isClosed_eq (by fun_prop : Continuous (fun x : Space => inner ℝ n x)) continuous_const

theorem compact_gaps {S : Set Space} (hS : IsCompact S) (v : Space) :
    IsCompact (gaps S v) := by
  apply (hS.prod hS).image
  fun_prop

theorem nonempty_gaps {S : Set Space} (hS : S.Nonempty) (v : Space) :
    (gaps S v).Nonempty := by
  obtain ⟨x, hx⟩ := hS
  exact ⟨_, ⟨(x, x), ⟨hx, hx⟩, rfl⟩⟩

theorem gap_le_width {S : Set Space} (hS : IsCompact S) (v : Space)
    {x y : Space} (hx : x ∈ S) (hy : y ∈ S) :
    inner ℝ v x - inner ℝ v y ≤ width S v := by
  apply le_csSup (compact_gaps hS v).bddAbove
  exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩

#check IsCompact.isGreatest_sSup
#check IsCompact.sSup_mem
#check IsCompact.exists_isMaxOn
#check inner_add_right
#check real_inner_smul_right
#check Convex
#check MeasureTheory.integral_Icc_eq_integral_Ioc
#check ConcaveOn.le_map_midpoint

end Coplanar



end Problem
