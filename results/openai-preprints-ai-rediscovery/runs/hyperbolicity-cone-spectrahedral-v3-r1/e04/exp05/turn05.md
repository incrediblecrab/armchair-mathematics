```lean
namespace BorderDet

abbrev Mat (n : Type) := Matrix n n ℝ

def double {n : Type} [DecidableEq n] (x : ℝ) (M : Mat n) : Mat (n ⊕ n) :=
  Matrix.fromBlocks (x • 1) M M (-(x • 1))

theorem double_square {n : Type} [Fintype n] [DecidableEq n]
    (x k : ℝ) (M : Mat n) (h : M * M = k • 1) :
    double x M * double x M = (x*x+k) • 1 := by
  classical
  rw [double, Matrix.fromBlocks_multiply]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, smul_smul, h, add_neg_cancel]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> by_cases he : i = j <;>
    simp [Matrix.one_apply, Matrix.fromBlocks, he, add_comm, smul_eq_mul]

theorem double_symm {n : Type} [DecidableEq n] (x : ℝ) (M : Mat n) (h : M.IsSymm) :
    (double x M).IsSymm := by
  change M.transpose = M at h
  change (double x M).transpose = double x M
  simp [double, Matrix.fromBlocks_transpose, h]

abbrev J := (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)
abbrev I := J ⊕ J
def H (v w q : ℝ) : Mat J := double v (double w (q • (1 : Mat (Fin 1))))
def G (u v w q : ℝ) : Mat I := double u (H v w q)
def s (u v w q : ℝ) := u+v+w+q
def a (u v w q : ℝ) := u*v + u*w + u*q + v*w + v*q + w*q
def b (u v w q : ℝ) := u*v*w + u*v*q + u*w*q + v*w*q
def C (u v w q : ℝ) : Mat I := s u v w q • 1 + G u v w q
def adjC (u v w q : ℝ) : Mat I := s u v w q • 1 - G u v w q
def k : I := Sum.inl (Sum.inl (Sum.inl 0))

theorem H_square (v w q : ℝ) :
    H v w q * H v w q = (v*v+(w*w+q*q)) • 1 := by
  apply double_square
  apply double_square
  simp [smul_smul]

theorem G_square (u v w q : ℝ) :
    G u v w q * G u v w q = (u*u+(v*v+(w*w+q*q))) • 1 :=
  double_square _ _ _ (H_square ..)

theorem C_symmetric (u v w q : ℝ) : (C u v w q).IsSymm := by
  have h : (G u v w q).IsSymm := by
    apply double_symm
    apply double_symm
    apply double_symm
    change (q • (1 : Mat (Fin 1))).transpose = _
    simp
  change (G u v w q).transpose = _ at h
  change (C u v w q).transpose = _
  simp [C, h]

theorem C_adjugate (u v w q : ℝ) :
    C u v w q * adjC u v w q = (2 * a u v w q) • 1 := by
  have h : s u v w q * s u v w q - (u*u+(v*v+(w*w+q*q))) = 2*a u v w q := by
    unfold s a
    ring
  simp only [C, adjC, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, G_square]
  rw [← h, sub_smul]
  abel

theorem diagonal_adjC (u v w q : ℝ) :
    adjC u v w q k k = s u v w q-u := by
  simp [adjC, G, double, k, Matrix.fromBlocks]

theorem border_clear (u v w q z : ℝ) :
    (6*z+2*s u v w q)*(2*a u v w q) -
      ((2*u)^2 * adjC u v w q k k + (2*v)^2 * adjC v u w q k k +
       (2*w)^2 * adjC w u v q k k + (2*q)^2 * adjC q u v w k k) =
        12 * (z*a u v w q+b u v w q) := by
  simp only [diagonal_adjC, a, b, s]
  ring

theorem scalar_blocks_det {n : Type} [DecidableEq n] [Fintype n]
    (l r c : ℝ) (M : Mat n) (hl : l ≠ 0) (hM : M*M = c • 1) :
    (Matrix.fromBlocks (l • (1 : Mat n)) M M (r • 1)).det =
      (l*r-c)^(Fintype.card n) := by
  let E := Matrix.fromBlocks (1 : Mat n) 0 (-M) (l • 1)
  have he : E * Matrix.fromBlocks (l • (1 : Mat n)) M M (r • 1) =
      Matrix.fromBlocks (l • (1 : Mat n)) M 0 ((l*r-c) • 1) := by
    dsimp [E]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, neg_add_cancel, hM, smul_smul,
      sub_smul, sub_eq_add_neg, add_comm]
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card n) hl)
  have hd := congrArg Matrix.det he
  simpa only [Matrix.det_mul, E, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul, Matrix.det_one, mul_one, one_mul] using hd

theorem det_C (u v w q : ℝ) (hn : s u v w q + u ≠ 0) :
    (C u v w q).det = (2*a u v w q)^4 := by
  have he : C u v w q = Matrix.fromBlocks ((s u v w q+u) • (1 : Mat J))
      (H v w q) (H v w q) ((s u v w q-u) • 1) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> by_cases h : i = j <;>
      simp [C, G, double, Matrix.fromBlocks, Matrix.one_apply, h, sub_eq_add_neg]
  rw [he, scalar_blocks_det _ _ _ _ hn (H_square ..)]
  have h : (s u v w q+u)*(s u v w q-u)-(v*v+(w*w+q*q)) = 2*a u v w q := by
    unfold s a
    ring
  rw [h]
  norm_num [J]

#check Matrix.blockDiagonal
#check Matrix.blockDiagonal_apply
#check Matrix.blockDiagonal_mul
#check Matrix.det_blockDiagonal
#check Matrix.det_fin_one
#check Matrix.mul_nonsing_inv
#check Matrix.PosDef.submatrix
end BorderDet
```
