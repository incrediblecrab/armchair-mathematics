import StapledonEhrhart.Witness

/-!
# Determinants det(I − tA) for the permutation matrices that occur

`Ak k` is rotation of `Fin 5` by k. det(I − c·Ak 1) = 1 − c⁵ by an explicit LU factorisation, and
Ak k for k ≠ 0 is conjugate to Ak 1. Block lemmas reduce det(I − tρ(g)) on ℤ^Idx to these and to
3 × 3 determinants.
-/

namespace Stapledon122

open Matrix Polynomial Equiv
open scoped BigOperators

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Rotation of `Fin 5` by `k`, as a matrix: `Ak k i j = 1` iff `i = j + k`. -/
def Ak (k : Fin 5) : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => if i = j + k then 1 else 0

theorem det_A1 (c : ℤ[X]) : det (1 - c • (Ak 1).map (Polynomial.C)) = 1 - c ^ 5 := by
  let L : Matrix (Fin 5) (Fin 5) ℤ[X] :=
    !![1, 0, 0, 0, 0; -c, 1, 0, 0, 0; 0, -c, 1, 0, 0; 0, 0, -c, 1, 0; 0, 0, 0, -c, 1]
  let U : Matrix (Fin 5) (Fin 5) ℤ[X] :=
    !![1, 0, 0, 0, -c; 0, 1, 0, 0, -c ^ 2; 0, 0, 1, 0, -c ^ 3; 0, 0, 0, 1, -c ^ 4;
      0, 0, 0, 0, 1 - c ^ 5]
  have hLU : 1 - c • (Ak 1).map (Polynomial.C) = L * U := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [Ak, L, U, Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] <;> ring
  have hL : det L = 1 := by
    calc
      det L = ∏ i, L i i := by
        apply Matrix.det_of_isLowerTriangular
        intro i j hij
        change i < j at hij
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
      _ = 1 := by simp [Fin.prod_univ_five, L]
  have hU : det U = 1 - c ^ 5 := by
    calc
      det U = ∏ i, U i i := by
        apply Matrix.det_of_isUpperTriangular
        intro i j hij
        change j < i at hij
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
      _ = 1 - c ^ 5 := by simp [Fin.prod_univ_five, U]
  rw [hLU, det_mul, hL, hU, one_mul]

private theorem map_C_matrix_one {n : Type} [DecidableEq n] :
    (1 : Matrix n n ℤ).map (Polynomial.C : ℤ →+* ℤ[X]) = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [Matrix.map_apply, Matrix.one_apply, h]

/-- Conjugating rotation by 1 into rotation by k with the permutation i ↦ k i. -/
theorem det_Ak (k : Fin 5) (hk : k ≠ 0) (c : ℤ[X]) :
    det (1 - c • (Ak k).map (Polynomial.C)) = 1 - c ^ 5 := by
  let P : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => if i = k * j then 1 else 0
  let Q : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => if j = k * i then 1 else 0
  have h : Ak k = P * Ak 1 * Q ∧ P * Q = 1 := by
    dsimp only [P, Q]
    fin_cases k <;> first | exact (hk rfl).elim | decide
  let toPoly := fun M : Matrix (Fin 5) (Fin 5) ℤ => M.map (Polynomial.C : ℤ →+* ℤ[X])
  have hrot : toPoly (Ak k) = toPoly P * toPoly (Ak 1) * toPoly Q := by
    simpa only [toPoly, Matrix.map_mul] using congrArg toPoly h.1
  have hpq : toPoly P * toPoly Q = 1 := by
    simpa only [toPoly, Matrix.map_mul, map_C_matrix_one] using congrArg toPoly h.2
  have hd : (toPoly P).det * (toPoly Q).det = 1 := by
    rw [← det_mul, hpq, det_one]
  calc
    det (1 - c • toPoly (Ak k)) =
        det (toPoly P * (1 - c • toPoly (Ak 1)) * toPoly Q) := by
      simp only [hrot, mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, hpq]
    _ = ((toPoly P).det * (toPoly Q).det) * det (1 - c • toPoly (Ak 1)) := by
      simp only [det_mul]
      ring
    _ = 1 - c ^ 5 := by
      rw [hd, one_mul]
      exact det_A1 c

private theorem det_one_sub_smul_id {n : Type} [Fintype n] [DecidableEq n] (c : ℤ[X]) :
    det ((1 : Matrix n n ℤ[X]) - c • 1) = (1 - c) ^ Fintype.card n := by
  calc
    _ = det ((1 - c) • (1 : Matrix n n ℤ[X])) := by rw [sub_smul, one_smul]
    _ = _ := by simp [Matrix.det_smul, smul_eq_mul]

theorem det_A0 (c : ℤ[X]) : det (1 - c • (Ak 0).map (Polynomial.C)) = (1 - c) ^ 5 := by
  have h : Ak 0 = 1 := by decide
  simp only [h, map_C_matrix_one, det_one_sub_smul_id, Fintype.card_fin]

theorem charpolyRev_fromBlocks_diag {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m m ℤ) (B : Matrix n n ℤ) :
    (fromBlocks A 0 0 B).charpolyRev = A.charpolyRev * B.charpolyRev := by
  have h : 1 - (X : ℤ[X]) • (fromBlocks A 0 0 B).map Polynomial.C =
      fromBlocks (1 - (X : ℤ[X]) • A.map Polynomial.C) 0 0
        (1 - (X : ℤ[X]) • B.map Polynomial.C) := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;>
      simp [Matrix.fromBlocks, Matrix.one_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.map_apply]
  unfold Matrix.charpolyRev
  rw [h, Matrix.det_fromBlocks_zero₂₁]

theorem charpolyRev_fromBlocks_anti {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) :
    (fromBlocks 0 A A 0).charpolyRev = det (1 - ((X : ℤ[X]) ^ 2) • (A * A).map (Polynomial.C)) := by
  let A' := A.map (Polynomial.C : ℤ →+* ℤ[X])
  have h : 1 - (X : ℤ[X]) • (fromBlocks 0 A A 0).map Polynomial.C =
      fromBlocks 1 (-((X : ℤ[X]) • A')) (-((X : ℤ[X]) • A')) 1 := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;>
      simp [A', Matrix.fromBlocks, Matrix.one_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.map_apply, Matrix.neg_apply]
  have hprod : ((X : ℤ[X]) • A') * ((X : ℤ[X]) • A') =
      ((X : ℤ[X]) ^ 2) • (A * A).map Polynomial.C := by
    simp only [A', smul_mul_assoc, mul_smul_comm, smul_smul, pow_two, Matrix.map_mul]
  unfold Matrix.charpolyRev
  rw [h, Matrix.det_fromBlocks_one₁₁, neg_mul_neg, hprod]

theorem charpolyRev_one {n : Type} [Fintype n] [DecidableEq n] :
    (1 : Matrix n n ℤ).charpolyRev = (1 - X) ^ Fintype.card n := by
  simp only [Matrix.charpolyRev, map_C_matrix_one, det_one_sub_smul_id]

theorem charpolyRev_swap :
    (!![0, 1, 0; 1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℤ).charpolyRev
      = (1 - X) ^ 2 * (1 + X) := by
  simp +decide [Matrix.charpolyRev, Matrix.det_fin_three, Matrix.one_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] <;> ring

theorem charpolyRev_cyc :
    (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ).charpolyRev = 1 - X ^ 3 := by
  simp +decide [Matrix.charpolyRev, Matrix.det_fin_three, Matrix.one_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] <;> ring

theorem charpolyRev_cyc' :
    (!![0, 1, 0; 0, 0, 1; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℤ).charpolyRev = 1 - X ^ 3 := by
  simp +decide [Matrix.charpolyRev, Matrix.det_fin_three, Matrix.one_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] <;> ring

theorem permMatrix_sumCongr {α β : Type} [DecidableEq α] [DecidableEq β] (a : Perm α)
    (b : Perm β) :
    (Perm.sumCongr a b).permMatrix ℤ = fromBlocks (a.permMatrix ℤ) 0 0 (b.permMatrix ℤ) := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;>
    simp [Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Perm.sumCongr,
      Equiv.sumCongr, Matrix.fromBlocks]
  all_goals simp [Pi.single_apply, eq_comm]

end Stapledon122
