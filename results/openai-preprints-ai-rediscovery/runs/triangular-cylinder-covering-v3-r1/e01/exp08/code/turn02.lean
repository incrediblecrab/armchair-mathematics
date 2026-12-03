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
    simp [paraCorr, Matrix.smul_apply, Matrix.add_apply] <;> ring

private theorem paraCorr_form (a b c : ℝ) (x : Fin 3 → ℝ) :
    star x ⬝ᵥ (paraCorr a b c).mulVec x =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 +
      2*a*x 0*x 1 + 2*b*x 0*x 2 + 2*c*x 1*x 2 := by
  simp [paraCorr, dotProduct, Matrix.mulVec, Fin.sum_univ_succ] <;> ring

private theorem para_S_posDef (a b c : ℝ) (hR : (paraCorr a b c).PosDef) :
    (paraCorr (-a/2) (-b/2) (-c/2)).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, paraCorr]
  · intro x hx
    let v : Fin 3 → ℝ := ![x 0, -(x 1)/2, -(x 2)/2]
    let w : Fin 3 → ℝ := ![0, x 1, -(x 2)]
    have hv : v ≠ 0 := by
      intro he
      apply hx
      funext i
      fin_cases i
      · simpa [v] using congrFun he 0
      · simpa [v] using congrFun he 1
      · simpa [v] using congrFun he 2
    have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp hR).2 hv
    have hn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hR.posSemidef).2 w
    rw [paraCorr_form] at hp hn ⊢
    simp [v, w] at hp hn
    linarith only [hp, hn]

#check Matrix.PosDef.inv
#check Matrix.PosDef.smul
#check Matrix.PosSemidef.smul
#check Matrix.inv_def
#check Matrix.nonsing_inv_mul
#check Matrix.mul_smul
#check Ring.inverse_eq_inv
#check Matrix.PosSemidef.add
#check Matrix.PosSemidef.eq_transpose_mul_self
#check Matrix.PosSemidef.isHermitian
#check EuclideanSpace.norm_eq
#check Real.sum_mul_le_sqrt_mul_sqrt



end Problem
