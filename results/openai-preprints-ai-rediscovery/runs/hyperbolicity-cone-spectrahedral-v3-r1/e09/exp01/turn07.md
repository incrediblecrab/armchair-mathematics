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
  simp only [map_add] at hh
  have hh' := congrArg (fun z : E => (2 : ℝ)⁻¹ • z) hh
  simpa only [← two_smul ℝ, smul_smul,
    inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] using hh'

noncomputable def fibrePair {n : Type*} [Fintype n] (u v : n → ℝ) :
    Matrix n n ℝ →ₗ[ℝ] ℝ where
  toFun Y := ∑ k, ∑ l, u k * Y k l * v l
  map_add' A B := by
    change (∑ k, ∑ l, u k * (A k l + B k l) * v l) =
      (∑ k, ∑ l, u k * A k l * v l) + ∑ k, ∑ l, u k * B k l * v l
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' t A := by
    change (∑ k, ∑ l, u k * (t * A k l) * v l) =
      t * ∑ k, ∑ l, u k * A k l * v l
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem fibrePair_rankOne {n : Type*} [Fintype n] (u v a : n → ℝ) :
    fibrePair u v (Matrix.vecMulVec a a) = (∑ k, a k * u k) * ∑ l, a l * v l := by
  change (∑ k, ∑ l, u k * (a k * a l) * v l) = _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

open scoped MatrixOrder Matrix.Norms.L2Operator

theorem fibre_real_gram {m : Type*} [Fintype m] [DecidableEq m]
    (C : Matrix m m ℝ) (hC : C.PosSemidef) :
    ∃ U : Matrix m m ℝ, ∀ i j, C i j = ∑ r, U r i * U r j := by
  let U := CFC.sqrt C
  have hself : star U = U := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg C)).star_eq
  have he : U.conjTranspose * U = C := by
    rw [← Matrix.star_eq_conjTranspose, hself]
    exact CFC.sqrt_mul_sqrt_self C hC.nonneg
  refine ⟨U, fun i j => ?_⟩
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun he.symm i) j

theorem fibre_tensor_entries_of_rankOne {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ) (y : m → n → ℝ)
    (C : Matrix m m ℝ) (hC : C.PosSemidef)
    (hrank : ∀ (a : n → ℝ) i j, T (Matrix.vecMulVec a a) i j =
      C i j * ((∑ k, a k * y i k) * ∑ l, a l * y j l)) :
    ∃ U : Matrix m m ℝ, ∀ Y : Matrix n n ℝ, Y.IsSymm → ∀ i j,
      T Y i j = (∑ r, U r i * U r j) * fibrePair (y i) (y j) Y := by
  obtain ⟨U, hU⟩ := fibre_real_gram C hC
  refine ⟨U, ?_⟩
  intro Y hY i j
  let L : Matrix n n ℝ →ₗ[ℝ] ℝ := {
    toFun := fun M => T M i j
    map_add' := by intro A B; simp
    map_smul' := by intro t A; simp }
  let R := C i j • fibrePair (y i) (y j)
  have he (a : n → ℝ) : L (Matrix.vecMulVec a a) = R (Matrix.vecMulVec a a) := by
    change T (Matrix.vecMulVec a a) i j = C i j * fibrePair (y i) (y j) (Matrix.vecMulVec a a)
    rw [fibrePair_rankOne, hrank]
  have hall := fibre_rankOne_ext L R he Y hY
  change T Y i j = C i j * fibrePair (y i) (y j) Y at hall
  rwa [← hU i j]
```
