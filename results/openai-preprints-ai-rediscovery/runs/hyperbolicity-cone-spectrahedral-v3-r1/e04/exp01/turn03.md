```lean
open scoped Topology BigOperators
open Filter Set Matrix

theorem er_boundary_tangent {a b c n q : ℝ} (ha : 0 < a)
    (hs : ∀ t u v : ℝ, 0 ≤ t → a*u + b*v ≤ 2*t →
      t^2 - (a*u + b*v)*t + c*u*v = 0 →
      0 ≤ t*n - u*(a*n) - v*q) :
    q = (b - c/a)*n := by
  have near {f : ℝ → ℝ} (hf : Continuous f) (h0 : 0 < f 0) :
      ∀ᶠ s in 𝓝 (0 : ℝ), 0 < f s :=
    hf.continuousAt (Ioi_mem_nhds h0)
  let F : ℝ → ℝ := fun s => s*((a*b-c)*n-a*q) + s^2*(c*q)
  have hm : IsLocalMin F 0 := by
    filter_upwards
      [near (f := fun s => a-s*c) (by fun_prop) (by simpa using ha),
       near (f := fun s => 2*(a-s*c) - (a*(1-s*b) + b*(s*(a-s*c))))
         (by fun_prop) (by simp; linarith)] with s h₁ h₂
    have H := hs (a-s*c) (1-s*b) (s*(a-s*c)) h₁.le (by linarith) (by ring)
    change F 0 ≤ F s
    dsimp [F]
    nlinarith only [H]
  have hd : HasDerivAt F ((a*b-c)*n-a*q) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).mul_const ((a*b-c)*n-a*q)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (c*q))) using 1 <;> simp [F] <;> rfl
  have he := hm.hasDerivAt_eq_zero hd
  field_simp [ha.ne']
  nlinarith only [he]

theorem er_smul_mv {m : Type} [Fintype m] (A : Matrix m m ℝ) (r : ℝ) (z : m → ℝ) :
    (r • A) *ᵥ z = r • (A *ᵥ z) := by
  ext i
  change (r • A i) ⬝ᵥ z = r • (A i ⬝ᵥ z)
  exact smul_dotProduct _ _ _

theorem er_top_quadratic {m : Type} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℝ) {a b c : ℝ} (ha : 0 < a)
    (h : ∀ t u v : ℝ, 0 ≤ t → a*u + b*v ≤ 2*t →
      t^2 - (a*u + b*v)*t + c*u*v = 0 →
      (t • (1 : Matrix m m ℝ) - u • A - v • B).PosSemidef)
    (z : m → ℝ) (hz : A *ᵥ z = a • z) :
    z ⬝ᵥ (B *ᵥ z) = (b-c/a)*(z ⬝ᵥ z) := by
  apply er_boundary_tangent ha
  intro t u v ht hle he
  have H := (h t u v ht hle he).dotProduct_mulVec_nonneg z
  simpa only [star_trivial, sub_mulVec, er_smul_mv, one_mulVec, hz,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] using H

theorem er_compress_of_quad {m k : Type} [Fintype m] (A B : Matrix m m ℝ)
    (hB : B.IsSymm) (a r : ℝ)
    (hq : ∀ z : m → ℝ, A *ᵥ z = a • z → z ⬝ᵥ (B *ᵥ z) = r*(z ⬝ᵥ z))
    (U : Matrix m k ℝ) (hU : ∀ j, A *ᵥ U.col j = a • U.col j) :
    Uᵀ * (B * U) = r • (Uᵀ * U) := by
  ext i j
  let z := U.col i
  let w := U.col j
  change z ⬝ᵥ (B *ᵥ w) = r * (z ⬝ᵥ w)
  have hzw : A *ᵥ (z+w) = a • (z+w) := by
    rw [mulVec_add, smul_add, hU i, hU j]
  have hcross : w ⬝ᵥ (B *ᵥ z) = z ⬝ᵥ (B *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose B w, hB.eq,
      dotProduct_comm]
  have hp := hq (z+w) hzw
  simp only [mulVec_add, add_dotProduct, dotProduct_add, hcross,
    hq z (hU i), hq w (hU j), dotProduct_comm w z] at hp
  linarith

#check Unitary.conjStarAlgAut_apply
#check Matrix.posSemidef_diagonal_iff
#check Matrix.diagonal_sub
#check Matrix.diagonal_smul
#check Matrix.IsHermitian.eigenvectorUnitary
#check Matrix.PosSemidef.diagonal
#check Matrix.IsHermitian.posSemidef_iff_dotProduct_mulVec
#check Matrix.PosSemidef.isHermitian
#check Finset.single_le_sum
#check OrthonormalBasis.ne_zero
#check dotProduct_self_eq_zero
#check Polynomial.aeval_def
#check MvPolynomial.pderiv
```
