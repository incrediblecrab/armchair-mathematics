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
  simp [fibrePull, Matrix.mul_assoc]

theorem fibrePull_q {d m : Type*} [Fintype d] [Fintype m]
    (L : Matrix d m ℝ) (A : Matrix d d ℝ) (z : m → ℝ) :
    glueQ (fibrePull L A) z = glueQ A (L.mulVec z) := by
  let R : Matrix m Unit ℝ := fun i _ => z i
  calc
    glueQ (fibrePull L A) z = fibrePull R (fibrePull L A) () () :=
      (fibrePull_entry R (fibrePull L A) () ()).symm
    _ = fibrePull (L * R) A () () := by rw [fibrePull_comp]
    _ = _ := fibrePull_entry (L * R) A () ()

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
    · simp [L, fibreTensorColumns, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    · intro s _ hs
      simp [Ne.symm hs]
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

theorem fibre_tensor_threshold {n m b c : Type*}
    [Fintype n] [Fintype m] [Fintype b] [Fintype c] [DecidableEq b]
    (Y Q : Matrix n n ℝ) (M : Matrix m m ℝ) (V : Matrix c m ℝ)
    (L : Matrix m b ℝ) (J : Matrix (b × n) b ℝ) (W : Submodule ℝ (m → ℝ))
    (hspan : ∀ w ∈ W, ∃ z, L.mulVec z = w)
    (hform : fibrePull L M = fibrePull J ((1 : Matrix b b ℝ) ⊗ₖ Y))
    (hforward : (Y - Q).PosSemidef → (M - V.conjTranspose * V).PosSemidef)
    (hdetect : (∀ w ∈ W, 0 ≤ glueQ (M - V.conjTranspose * V) w) → (Y - Q).PosSemidef) :
    (Y - Q).PosSemidef ↔
      (fibrePull J ((1 : Matrix b b ℝ) ⊗ₖ Y) - (V * L).conjTranspose * (V * L)).PosSemidef := by
  have hg : fibrePull L (V.conjTranspose * V) = (V * L).conjTranspose * (V * L) := by
    simp [fibrePull, Matrix.mul_assoc]
  rw [← hform, ← hg, ← map_sub]
  constructor
  · intro h
    exact fibrePull_psd L (hforward h)
  · intro h
    apply hdetect
    intro w hw
    obtain ⟨z, rfl⟩ := hspan w hw
    rw [← fibrePull_q, glueQ_eq]
    exact h.dotProduct_mulVec_nonneg z

#find ∃ s : Finset _, ↑s ⊆ _ ∧ Submodule.span _ (↑s : Set _) = _
#find _ ∈ Submodule.span _ _ ↔ ∃ s : Finset _, _ ∧ _ ∈ Submodule.span _ _
```
