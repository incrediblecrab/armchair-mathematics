```lean
open scoped Kronecker

noncomputable def fibrePull {d m : Type*} [Fintype d] (L : Matrix d m ℝ) :
    Matrix d d ℝ →ₗ[ℝ] Matrix m m ℝ where
  toFun A := L.conjTranspose * A * L
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem fibrePull_entry {d m : Type*} [Fintype d] (L : Matrix d m ℝ)
    (A : Matrix d d ℝ) (i j : m) :
    fibrePull L A i j = ∑ k, ∑ l, L k i * A k l * L l j := by
  change (L.conjTranspose * A * L) i j = _
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.mul_sum, mul_assoc]

theorem fibrePull_psd {d m : Type*} [Fintype d] (L : Matrix d m ℝ)
    {A : Matrix d d ℝ} (hA : A.PosSemidef) : (fibrePull L A).PosSemidef :=
  hA.conjTranspose_mul_mul_same L

theorem fibrePull_comp {d m b : Type*} [Fintype d] [Fintype m]
    (L : Matrix d m ℝ) (R : Matrix m b ℝ) (A : Matrix d d ℝ) :
    fibrePull R (fibrePull L A) = fibrePull (L * R) A := by
  simp [fibrePull, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem fibrePull_q {d m : Type*} [Fintype d] [Fintype m]
    (L : Matrix d m ℝ) (A : Matrix d d ℝ) (z : m → ℝ) :
    glueQ (fibrePull L A) z = glueQ A (L.mulVec z) := by
  let R : Matrix m Unit ℝ := fun i _ => z i
  have he := congrFun (congrFun (fibrePull_comp L R A) ()) ()
  simpa only [fibrePull_entry, R, Matrix.mul_apply, Matrix.mulVec, dotProduct, glueQ] using he

theorem fibrePull_fibre_zero {d m : Type*} [Fintype d] (L : Matrix d m ℝ)
    (A : Matrix d d ℝ) (i : m) (hk : A.mulVec (fun k => L k i) = 0) :
    fibrePull L A i i = 0 := by
  rw [fibrePull_entry]
  have h (k : d) : ∑ l, A k l * L l i = 0 := congrFun hk k
  simp only [mul_assoc, ← Finset.mul_sum, h, mul_zero, Finset.sum_const_zero]

noncomputable def fibreTensorColumns {n b : Type*}
    (y : b → n → ℝ) (U : Matrix b b ℝ) : Matrix (b × n) b ℝ :=
  fun q i => U q.1 i * y i q.2

theorem fibreTensorColumns_entry {n b : Type*} [Fintype n] [Fintype b] [DecidableEq b]
    (y : b → n → ℝ) (U : Matrix b b ℝ) (Y : Matrix n n ℝ) (i j : b) :
    fibrePull (fibreTensorColumns y U) ((1 : Matrix b b ℝ) ⊗ₖ Y) i j =
      (∑ r, U r i * U r j) * ∑ k, ∑ l, y i k * Y k l * y j l := by
  classical
  let L := fibreTensorColumns y U
  have h (r : b) (k : n) :
      (((1 : Matrix b b ℝ) ⊗ₖ Y) * L) (r,k) j = U r j * ∑ l, Y k l * y j l := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simp [Matrix.kronecker_apply, L, fibreTensorColumns, Finset.mul_sum,
        mul_comm, mul_left_comm, mul_assoc]
    · intro s _ hs
      simp [Matrix.kronecker_apply, Matrix.one_apply, Ne.symm hs]
    · simp
  change (L.conjTranspose * ((1 : Matrix b b ℝ) ⊗ₖ Y) * L) i j = _
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [h]
  simp only [Matrix.conjTranspose_apply, star_trivial, L, fibreTensorColumns, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem fibre_tensor_isometric_forms {n m b : Type*}
    [Fintype n] [Fintype m] [Fintype b] [DecidableEq n] [DecidableEq m] [DecidableEq b]
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ) (hI : T 1 = 1)
    (L : Matrix m b ℝ) (y : b → n → ℝ) (U : Matrix b b ℝ)
    (hentry : ∀ Y : Matrix n n ℝ, Y.IsSymm → ∀ i j,
      fibrePull L (T Y) i j = (∑ r, U r i * U r j) *
        ∑ k, ∑ l, y i k * Y k l * y j l) :
    (∀ Y : Matrix n n ℝ, Y.IsSymm →
      fibrePull L (T Y) = fibrePull (fibreTensorColumns y U) ((1 : Matrix b b ℝ) ⊗ₖ Y)) ∧
    (∀ z : b → ℝ, glueQ (1 : Matrix m m ℝ) (L.mulVec z) =
      glueQ (1 : Matrix (b × n) (b × n) ℝ) ((fibreTensorColumns y U).mulVec z)) := by
  have hall (Y : Matrix n n ℝ) (hY : Y.IsSymm) :
      fibrePull L (T Y) = fibrePull (fibreTensorColumns y U) ((1 : Matrix b b ℝ) ⊗ₖ Y) := by
    ext i j
    rw [hentry Y hY, fibreTensorColumns_entry]
  refine ⟨hall, ?_⟩
  have h := hall 1 (by simp [Matrix.IsSymm])
  rw [hI, Matrix.one_kronecker_one] at h
  intro z
  rw [← fibrePull_q, h, fibrePull_q]
```
