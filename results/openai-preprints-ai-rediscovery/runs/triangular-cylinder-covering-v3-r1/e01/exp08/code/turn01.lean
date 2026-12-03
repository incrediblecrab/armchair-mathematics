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


private def paraCorr (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, a, b; a, 1, c; b, c, 1]

private theorem para_cofactor_identity (a b c : ℝ) :
    (4 : ℝ) • (paraCorr (-a/2) (-b/2) (-c/2)).adjugate =
      (3 : ℝ) • paraCorr a b c + (paraCorr a b c).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [paraCorr, Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_fin_two,
      Matrix.submatrix, Fin.succAbove, Matrix.smul_apply, Matrix.add_apply] <;> ring

#check Matrix.adjugate_fin_three
#check Matrix.PosDef
#check Matrix.PosDef.adjugate
#check Matrix.PosSemidef.adjugate
#check Matrix.PosDef.add_posSemidef
#check Matrix.PosSemidef.diagonal
#check Matrix.posDef_iff_dotProduct_mulVec
#check Matrix.posSemidef_iff_dotProduct_mulVec
#check Matrix.PosDef.det_pos
#check Matrix.PosDef.submatrix
#check Matrix.mul_adjugate
#check Matrix.dotProduct_mulVec



end Problem
