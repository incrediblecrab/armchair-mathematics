```lean
open Matrix
open scoped BigOperators

theorem graph_deriv_mulVec {R n : Type} [CommRing R] [Algebra ℝ R] [Fintype n]
    (D : Derivation ℝ R R) (K : Matrix n n R) (v : n → R) :
    (fun j => D (K.mulVec v j)) =
      (K.map D).mulVec v + K.mulVec (fun j => D (v j)) := by
  funext j
  change D (∑ k, K j k * v k) =
    (∑ k, D (K j k) * v k) + ∑ k, K j k * D (v k)
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem graph_deriv_null {R n : Type} [CommRing R] [Algebra ℝ R] [Fintype n]
    (D : Derivation ℝ R R) (K : Matrix n n R) (v : n → R)
    (hs : K.IsSymm) (hv : K.mulVec v = 0) :
    v ⬝ᵥ (K.map D).mulVec v = 0 := by
  have h := graph_deriv_mulVec D K v
  rw [hv] at h
  have he : (K.map D).mulVec v + K.mulVec (fun j => D (v j)) = 0 := by
    simpa using h.symm
  have hl : v ᵥ* K = 0 := by
    rw [← hs, Matrix.vecMul_transpose, hv]
  have hg := congrArg (fun w => v ⬝ᵥ w) he
  simpa only [dotProduct_add, Matrix.dotProduct_mulVec v K, hl, zero_dotProduct,
    add_zero, dotProduct_zero] using hg

theorem graph_scalar_pair {R n : Type} [CommRing R] [Fintype n]
    (a : R) (B : Matrix n n R) (v w : n → R) :
    w ⬝ᵥ (a • B).mulVec v = a * (w ⬝ᵥ B.mulVec v) := by
  have h : (a • B).mulVec v = a • B.mulVec v := by
    funext j
    change (∑ k, (a * B j k) * v k) = a * ∑ k, B j k * v k
    simp only [Finset.mul_sum, mul_assoc]
  rw [h, dotProduct_smul, smul_eq_mul]

theorem graph_rayleigh_identity {R n : Type} [CommRing R] [Algebra ℝ R] [Fintype n]
    (D : Derivation ℝ R R) (a b : R) (B Z E : Matrix n n R) (v : n → R)
    (hB : ∀ j k, D (B j k) = E j k) (hZ : ∀ j k, D (Z j k) = 0)
    (hs : (a • B - b • Z).IsSymm) (hv : (a • B - b • Z).mulVec v = 0) :
    (a * D b - b * D a) * (v ⬝ᵥ Z.mulVec v) = a^2 * (v ⬝ᵥ E.mulVec v) := by
  have hd : (a • B - b • Z).map D = D a • B + a • E - D b • Z := by
    ext j k
    change D (a * B j k - b * Z j k) =
      D a * B j k + a * E j k - D b * Z j k
    rw [map_sub, Derivation.leibniz, Derivation.leibniz, hB, hZ]
    simp only [smul_eq_mul]
    ring
  have h₁ := graph_deriv_null D _ v hs hv
  rw [hd, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
    graph_scalar_pair, graph_scalar_pair, graph_scalar_pair] at h₁
  have h₂ := congrArg (fun w => v ⬝ᵥ w) hv
  simp only [Matrix.sub_mulVec, dotProduct_sub, graph_scalar_pair, dotProduct_zero] at h₂
  linear_combination -(a * h₁) + D a * h₂

#check Matrix.transpose_mul
#check Matrix.transpose_map
#check Matrix.IsSymm.smul
#check Matrix.IsSymm.sub
#check Matrix.IsSymm.add
#check Matrix.IsSymm.sum
#check Matrix.mulVec_transpose
#check Matrix.map_apply
#check RingHom.mapMatrix_apply
#check RingHom.mapMatrix_mul
#check Matrix.conjTranspose_eq_transpose_of_trivial
#check MvPolynomial.C_apply
#check MvPolynomial.eval₂Hom_C
#check MvPolynomial.eval_C
#check MvPolynomial.pderiv_X_self
#check Matrix.PosSemidef.exists_eq_transpose_mul_self
open scoped MatrixOrder
example {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (h : A.PosSemidef) :
    ∃ T : Matrix n n ℝ, A = T.transpose * T := by
  simpa using CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr h)
```
