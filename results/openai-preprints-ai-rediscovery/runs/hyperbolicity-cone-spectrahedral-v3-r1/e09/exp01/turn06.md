```lean
theorem fibre_rankOne_ext {n E : Type*} [Fintype n] [AddCommGroup E] [Module ℝ E]
    (T S : Matrix n n ℝ →ₗ[ℝ] E)
    (h : ∀ a : n → ℝ, T (Matrix.vecMulVec a a) = S (Matrix.vecMulVec a a))
    (Y : Matrix n n ℝ) (hY : Y.IsSymm) : T Y = S Y := by
  classical
  have mix (u v : n → ℝ) :
      T (Matrix.vecMulVec u v + Matrix.vecMulVec v u) =
      S (Matrix.vecMulVec u v + Matrix.vecMulVec v u) := by
    have he : Matrix.vecMulVec u v + Matrix.vecMulVec v u =
        Matrix.vecMulVec (u + v) (u + v) - Matrix.vecMulVec u u - Matrix.vecMulVec v v := by
      rw [Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.vecMulVec_add]
      abel
    simp only [he, map_sub, h]
  let d (k l : n) : ℝ := if k = l then 1 else 0
  have he : Y + Y = ∑ k, (Matrix.vecMulVec (d k) (Y k) + Matrix.vecMulVec (Y k) (d k)) := by
    ext i j
    have hij : Y j i = Y i j := congrFun (congrFun hY i) j
    simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.add_apply, d,
      ite_mul, mul_ite, Finset.sum_add_distrib, hij]
  have hh : T (Y + Y) = S (Y + Y) := by
    simp only [he, map_sum, mix]
  have hh' := congrArg (fun z : E => (2 : ℝ)⁻¹ • z) hh
  simpa only [map_add, ← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] using hh'

theorem fibre_gram_rescale {n m : Type*} [Fintype m] [DecidableEq m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ) (b : n → ℝ)
    (hpos : (T (Matrix.vecMulVec b b)).PosSemidef)
    (f : m → ℝ) (hf : ∀ i, f i ≠ 0) :
    ∃ C : Matrix m m ℝ, C.PosSemidef ∧
      ∀ i j, C i j = T (Matrix.vecMulVec b b) i j / (f i * f j) := by
  classical
  let D := Matrix.diagonal (fun i => (f i)⁻¹)
  refine ⟨D.conjTranspose * T (Matrix.vecMulVec b b) * D,
    hpos.conjTranspose_mul_mul_same D, ?_⟩
  intro i j
  simp [D, Matrix.diagonal_mul, Matrix.mul_diagonal, div_eq_mul_inv, mul_comm, mul_assoc,
    mul_left_comm]

open scoped MatrixOrder
#check Matrix.nonneg_iff_posSemidef
#check Matrix.PosSemidef.nonneg
#check CFC.sqrt_mul_sqrt_self
#check CFC.sqrt_nonneg
#check IsSelfAdjoint.of_nonneg
#check IsSelfAdjoint.star_eq
#check star_eq_conjTranspose
#check Matrix.star_eq_conjTranspose
#check Matrix.posSemidef_iff_dotProduct_mulVec
#check Matrix.PosDef.sub_smul_one
#check Matrix.IsHermitian.posDef_iff_eigenvalues_pos
#check Matrix.IsHermitian.mulVec_eigenvectorBasis
```
