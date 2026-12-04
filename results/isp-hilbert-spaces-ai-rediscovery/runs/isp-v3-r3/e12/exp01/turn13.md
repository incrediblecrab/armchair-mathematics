```lean
noncomputable def coupledAbsIter : ℕ → Polynomial ℝ
  | 0 => 0
  | n + 1 => coupledAbsIter n +
      Polynomial.C (1 / 2) * (Polynomial.X ^ 2 - coupledAbsIter n ^ 2)

def coupledPlane (a c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a - c, c * (2 * a - c); 1, -(a - c)]

theorem coupledPlane_square (a c : ℝ) :
    coupledPlane a c ^ 2 =
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) (a ^ 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coupledPlane, pow_two, Matrix.mul_apply, Fin.sum_univ_two,
      Algebra.algebraMap_eq_smul_one, Matrix.one_apply] <;> ring

theorem coupledAbsIter_scalar_on_plane (a c : ℝ) (n : ℕ) :
    Polynomial.aeval (coupledPlane a c) (coupledAbsIter n) =
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) ((coupledAbsIter n).eval a) := by
  induction n with
  | zero => simp [coupledAbsIter]
  | succ n ih =>
    simp only [coupledAbsIter, map_add, map_mul, map_sub, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ih]
    rw [coupledPlane_square, map_pow]

theorem coupledAbsIter_error_step (a : ℝ) (n : ℕ) :
    a - (coupledAbsIter (n + 1)).eval a =
      (a - (coupledAbsIter n).eval a) *
        (1 - a + (a - (coupledAbsIter n).eval a) / 2) := by
  simp [coupledAbsIter]
  ring

theorem coupledAbsIter_error_lower (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (n : ℕ) :
    a * (1 - a) ^ n ≤ a - (coupledAbsIter n).eval a := by
  induction n with
  | zero => simp [coupledAbsIter]
  | succ n ih =>
    rw [coupledAbsIter_error_step, pow_succ, ← mul_assoc]
    have h := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ha')
    nlinarith [sq_nonneg (a - (coupledAbsIter n).eval a)]

theorem coupled_filter_corner (a c : ℝ) (n : ℕ) :
    (Polynomial.aeval (coupledPlane a c) (coupledAbsIter n - Polynomial.X)) 0 0 =
      c - (a - (coupledAbsIter n).eval a) := by
  rw [map_sub, Polynomial.aeval_X, coupledAbsIter_scalar_on_plane]
  simp [coupledPlane, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  <;> ring
```
