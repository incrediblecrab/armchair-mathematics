```lean
open Matrix
open scoped BigOperators MatrixOrder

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
  have he : (K.map D).mulVec v + K.mulVec (fun j => D (v j)) = 0 := by
    funext j
    have hj := congrFun h.symm j
    simpa only [hv, Pi.zero_apply, map_zero] using hj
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

theorem graph_psd_gram_lift {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
    (f : ℝ →+* R) (A : Matrix n n ℝ) (hA : A.PosSemidef) :
    ∃ T : Matrix n n R, f.mapMatrix A = T.transpose * T := by
  obtain ⟨T, hT⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr hA)
  change A = T.conjTranspose * T at hT
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hT
  refine ⟨f.mapMatrix T, ?_⟩
  rw [hT, map_mul]
  rfl

theorem graph_gram_dot {R n : Type} [CommRing R] [Fintype n]
    (T : Matrix n n R) (v w : n → R) :
    w ⬝ᵥ (T.transpose * T).mulVec v = T.mulVec w ⬝ᵥ T.mulVec v := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem graph_poly_sq_faithful {I n : Type} [Fintype n] (g : n → MvPolynomial I ℝ)
    (h : g ⬝ᵥ g = 0) : g = 0 := by
  classical
  change ∑ j, g j * g j = 0 at h
  funext j
  apply MvPolynomial.funext
  intro x
  change MvPolynomial.eval x (g j) = MvPolynomial.eval x 0
  rw [map_zero]
  have hh := congrArg (MvPolynomial.eval x) h
  simp only [map_sum, map_mul, map_zero] at hh
  have hle : MvPolynomial.eval x (g j) * MvPolynomial.eval x (g j) ≤
      ∑ k, MvPolynomial.eval x (g k) * MvPolynomial.eval x (g k) :=
    Finset.single_le_sum (fun k _ => mul_self_nonneg (MvPolynomial.eval x (g k)))
      (Finset.mem_univ j)
  rw [hh] at hle
  exact (mul_eq_zero.mp (le_antisymm hle (mul_self_nonneg _))).elim id id

theorem graph_common_weight {I n : Type} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℝ) (hz : Z.PosSemidef) (v : n → MvPolynomial I ℝ)
    (hn : ((MvPolynomial.C : ℝ →+* MvPolynomial I ℝ).mapMatrix Z).mulVec v ≠ 0) :
    ∃ g : n → MvPolynomial I ℝ, g ⬝ᵥ g ≠ 0 ∧
      g ⬝ᵥ g = v ⬝ᵥ ((MvPolynomial.C : ℝ →+* MvPolynomial I ℝ).mapMatrix Z).mulVec v := by
  obtain ⟨T, hT⟩ := graph_psd_gram_lift (MvPolynomial.C : ℝ →+* MvPolynomial I ℝ) Z hz
  refine ⟨T.mulVec v, ?_, by rw [hT, graph_gram_dot]⟩
  intro h
  apply hn
  rw [hT, ← Matrix.mulVec_mulVec, graph_poly_sq_faithful _ h, Matrix.mulVec_zero]
```
