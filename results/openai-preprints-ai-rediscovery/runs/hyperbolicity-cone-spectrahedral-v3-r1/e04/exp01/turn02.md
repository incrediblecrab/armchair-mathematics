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
  simpa only [star_trivial, sub_mulVec, smul_mulVec_assoc, one_mulVec, hz,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] using H

#check Matrix.IsHermitian.trace_eq_sum_eigenvalues
#check Matrix.IsHermitian.mulVec_eigenvectorBasis
#check Matrix.IsHermitian.eigenvectorBasis
#check Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg
#check Matrix.IsHermitian.spectral_theorem
#check Matrix.IsHermitian.ext
#check Matrix.vecMul_transpose
#check Matrix.transpose_mulVec
#check Matrix.dotProduct_mulVec
#check Matrix.mulVec_mulVec
#check Matrix.dotProduct_comm
#check Matrix.single_dotProduct
#check Matrix.mulVec_single
#check Matrix.dotProduct_single
#check MvPolynomial.IsHomogeneous.eval₂_smul
#check MvPolynomial.IsHomogeneous.eval_smul
#check MvPolynomial.eval₂Hom_comp_C
#check Polynomial.eval₂_at_apply
#check MvPolynomial.map_eval₂Hom
```
