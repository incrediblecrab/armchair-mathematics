```lean
namespace CliffordBorder

abbrev Mat (n : Type) := Matrix n n ℝ

def double {n : Type} [DecidableEq n] (x : ℝ) (M : Mat n) : Mat (n ⊕ n) :=
  Matrix.fromBlocks (x • 1) M M (-(x • 1))

theorem double_square {n : Type} [Fintype n] [DecidableEq n]
    (x k : ℝ) (M : Mat n) (h : M * M = k • 1) :
    double x M * double x M = (x*x+k) • 1 := by
  classical
  rw [double, Matrix.fromBlocks_multiply]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, smul_smul, h, add_neg_cancel,
    neg_add_cancel]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.one_apply, Matrix.fromBlocks, add_mul, add_comm, smul_eq_mul]

theorem double_symm {n : Type} [DecidableEq n] (x : ℝ) (M : Mat n) (h : M.IsSymm) :
    (double x M).IsSymm := by
  change M.transpose = M at h
  change (double x M).transpose = double x M
  simp [double, Matrix.fromBlocks_transpose, h]

abbrev I₈ := ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ⊕ ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))

def G (u v w q : ℝ) : Mat I₈ := double u (double v (double w (q • (1 : Mat (Fin 1)))))

def C (u v w q : ℝ) : Mat I₈ := (u+v+w+q) • 1 + G u v w q

def adjC (u v w q : ℝ) : Mat I₈ := (u+v+w+q) • 1 - G u v w q

def a (u v w q : ℝ) := u*v + u*w + u*q + v*w + v*q + w*q
def b (u v w q : ℝ) := u*v*w + u*v*q + u*w*q + v*w*q

theorem G_square (u v w q : ℝ) :
    G u v w q * G u v w q = (u*u+(v*v+(w*w+q*q))) • 1 := by
  apply double_square
  apply double_square
  apply double_square
  simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem G_symm (u v w q : ℝ) : (G u v w q).IsSymm := by
  apply double_symm
  apply double_symm
  apply double_symm
  change (q • (1 : Mat (Fin 1))).transpose = _
  simp

theorem C_adjugate (u v w q : ℝ) :
    C u v w q * adjC u v w q = (2 * a u v w q) • 1 := by
  simp only [C, adjC, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, G_square]
  rw [sub_add_sub_cancel, ← sub_smul]
  congr 1
  unfold a
  ring

def k : I₈ := Sum.inl (Sum.inl (Sum.inl 0))

theorem diagonal_adjC (u v w q : ℝ) :
    adjC u v w q k k = u+v+w+q-u := by
  simp [adjC, G, double, k, Matrix.fromBlocks]

theorem border_clear (u v w q z : ℝ) :
    (6*z+2*(u+v+w+q))*(2*a u v w q) -
      ((2*u)^2 * adjC u v w q k k + (2*v)^2 * adjC v u w q k k +
       (2*w)^2 * adjC w u v q k k + (2*q)^2 * adjC q u v w k k) =
        12 * (z*a u v w q+b u v w q) := by
  simp only [diagonal_adjC, a, b]
  ring

#check Matrix.det_fromBlocks₂₂
#check Matrix.PosDef.fromBlocks₂₂
#check Matrix.PosSemidef.fromBlocks₂₂
#check Matrix.IsHermitian.eigenvalues
#check Matrix.IsHermitian.charpoly_eq
#check Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg
#check Matrix.nonsing_inv_mul
#check Matrix.inv_mul_cancel_left_of_invertible
#check Matrix.det_fromBlocks_zero₂₁
#check Matrix.PosDef.isUnit
#check Matrix.isUnit_iff_isUnit_det
end CliffordBorder
```
