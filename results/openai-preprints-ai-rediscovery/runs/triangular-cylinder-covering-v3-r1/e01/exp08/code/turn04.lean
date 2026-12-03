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
  simp [paraCorr, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
  ring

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

private theorem para_matrix_certificate (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.PosDef) (hd : ∀ i, Q i i ≤ 1) :
    ∃ S : Matrix (Fin 3) (Fin 3) ℝ, (∀ i, S i i = 1) ∧ S.PosDef ∧
      ((4 : ℝ) • S.adjugate - (3 : ℝ) • Q).PosDef := by
  let R := paraCorr (Q 0 1) (Q 0 2) (Q 1 2)
  let S := paraCorr (-(Q 0 1)/2) (-(Q 0 2)/2) (-(Q 1 2)/2)
  let D := Matrix.diagonal (fun i => 1 - Q i i)
  have hsym (i j : Fin 3) : Q j i = Q i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ.isHermitian i) j
  have hRD : R = Q + D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp (config := {decide := true}) [R, D, paraCorr, Matrix.diagonal, Matrix.add_apply] <;>
      first | exact hsym _ _ | ring
  have hD : D.PosSemidef :=
    Matrix.PosSemidef.diagonal (fun i => sub_nonneg.mpr (hd i))
  have hR : R.PosDef := hRD ▸ hQ.add_posSemidef hD
  have hAdj : R.adjugate.PosDef := by
    have hi := hR.inv.smul hR.det_pos
    rwa [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul,
      mul_inv_cancel₀ hR.det_pos.ne', one_smul] at hi
  refine ⟨S, ?_, para_S_posDef _ _ _ hR, ?_⟩
  · intro i
    fin_cases i <;> rfl
  · have hid : (4 : ℝ) • S.adjugate = (3 : ℝ) • R + R.adjugate :=
      para_cofactor_identity _ _ _
    have heq : (4 : ℝ) • S.adjugate - (3 : ℝ) • Q =
        R.adjugate + (3 : ℝ) • D := by
      rw [hid, hRD, smul_add]
      abel
    rw [heq]
    exact hAdj.add_posSemidef (hD.smul (by norm_num : 0 ≤ (3 : ℝ)))

private theorem para_factor_ball_in_cube (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hd : ∀ i, (A * A.transpose) i i = 1)
    (x : Fin 3 → ℝ) (hx : ∑ j, x j ^ 2 ≤ 1) :
    ∀ i, |A.mulVec x i| ≤ 1 := by
  intro i
  have hrow : ∑ j, A i j ^ 2 = 1 := by
    simpa [Matrix.mul_apply, pow_two] using hd i
  have upper (y : Fin 3 → ℝ) (hy : ∑ j, y j ^ 2 ≤ 1) : A.mulVec y i ≤ 1 := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => A i j) y
    have h : A.mulVec y i ≤ Real.sqrt (∑ j, y j ^ 2) := by
      simpa [Matrix.mulVec, dotProduct, hrow] using hcs
    exact h.trans (by simpa using Real.sqrt_le_sqrt hy)
  refine abs_le.mpr ⟨?_, upper x hx⟩
  have hn := upper (-x) (by simpa using hx)
  simpa [Matrix.mulVec, dotProduct] using neg_le_neg hn



end Problem
