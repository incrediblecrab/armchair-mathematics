```lean
noncomputable def fibreEntryB {n m : Type*}
    (T : Matrix n n ℝ →ₗ[ℝ] Matrix m m ℝ) (i j : m) :
    (n → ℝ) →ₗ[ℝ] (n → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => T (Matrix.vecMulVec a b) i j)
    (by intro a b c; simp [Matrix.add_vecMulVec])
    (by intro r a b; simp [Matrix.smul_vecMulVec])
    (by intro a b c; simp [Matrix.vecMulVec_add])
    (by intro r a b; simp [Matrix.vecMulVec_smul])

theorem fibre_outer_psd {n : Type*} [Fintype n] (a : n → ℝ) :
    (Matrix.vecMulVec a a).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    change a j * a i = a i * a j
    ring
  · intro v
    rw [← glueQ_eq]
    have he : glueQ (Matrix.vecMulVec a a) v = (∑ i, v i * a i)^2 := by
      simp only [glueQ, Matrix.vecMulVec_apply, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    exact sq_nonneg _

theorem fibre_psd_entry_cauchy {m : Type*} [Fintype m] (A : Matrix m m ℝ)
    (hA : A.PosSemidef) (i j : m) : A i j ^ 2 ≤ A i i * A j j := by
  classical
  have hs : A j i = A i j := congrFun (congrFun hA.isHermitian i) j
  have test (u v : ℝ) : 0 ≤ A i i*u^2 + 2*A i j*(u*v) + A j j*v^2 := by
    let w := fun k : m => (if k = i then u else 0) + (if k = j then v else 0)
    have hh := hA.dotProduct_mulVec_nonneg w
    rw [← glueQ_eq] at hh
    simp [glueQ, w, add_mul, mul_add, ite_mul, mul_ite, Finset.sum_add_distrib] at hh
    rw [hs] at hh
    linarith only [show A i i*u^2 + 2*A i j*(u*v) + A j j*v^2 =
      (u*A i i*u + v*A j i*u) + (u*A i j*v + v*A j j*v) by rw [hs]; ring, hh]
  have hp := hA.diag_nonneg (i := i)
  rcases hp.eq_or_lt with he | hp
  · rw [← he, zero_mul] at test ⊢
    by_cases hq : A i j = 0
    · simp [hq]
    · have hbad := test (-(A j j+1)/(2*A i j)) 1
      have hc : 2*A i j * (-(A j j+1)/(2*A i j)) = -(A j j+1) := by field_simp [hq]
      simp only [zero_mul, zero_add, mul_one, one_pow, hc] at hbad
      linarith
  · have hh : 0 ≤ A i i*(A i i*A j j-A i j^2) := calc
      0 ≤ _ := test (A i j) (-(A i i))
      _ = _ := by ring
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hp)

example {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ)
    (h : A.PosSemidef) : ∃ U : Matrix m m ℝ, A = U.conjTranspose * U := by
  exact?
```

