import Mathlib

namespace Problem

noncomputable def linePolynomial {ι : Type} (p : MvPolynomial ι ℝ) (e x : ι → ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) p

def IsHyperbolic {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Prop :=
  (∃ d : ℕ, p.IsHomogeneous d) ∧ MvPolynomial.eval e p ≠ 0 ∧
    ∀ (x : ι → ℝ) (t : ℂ), Polynomial.aeval t (linePolynomial p e x) = 0 → t.im = 0

def hyperbolicityCone {ι : Type} (p : MvPolynomial ι ℝ) (e : ι → ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∀ t : ℂ, Polynomial.aeval t (linePolynomial p e x) = 0 → t.im = 0 ∧ 0 ≤ t.re}

def IsSpectrahedral {ι : Type} [Fintype ι] (K : Set (ι → ℝ)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ A : ι → Matrix (Fin N) (Fin N) ℝ, (∀ i, (A i).IsSymm) ∧
    K = {x : ι → ℝ | (∑ i, x i • A i).PosSemidef}

def P : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : MvPolynomial ι ℝ) (e : ι → ℝ),
    IsHyperbolic p e → IsSpectrahedral (hyperbolicityCone p e)


open Matrix in
theorem vamos_boundary_pair {σ n r : Type} [Fintype σ] [Fintype n] [Fintype r]
    (B : σ → Matrix r n ℝ) (D : Matrix r n ℝ)
    (x y : σ → ℝ) (z t : ℝ) (k l : n → ℝ)
    (hx : ((∑ i, x i • ((B i).transpose * B i)) + z • (D.transpose * D)).mulVec k = 0)
    (hy : ((∑ i, y i • ((B i).transpose * B i)) + t • (D.transpose * D)).mulVec l = 0) :
    (t - z) * (D.mulVec l ⬝ᵥ D.mulVec k) =
      ∑ i, (x i - y i) * ((B i).mulVec l ⬝ᵥ (B i).mulVec k) := by
  classical
  have hb (A : Matrix r n ℝ) (v w : n → ℝ) :
      v ⬝ᵥ (A.transpose * A).mulVec w = A.mulVec v ⬝ᵥ A.mulVec w := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have he (u : σ → ℝ) (s : ℝ) (v w : n → ℝ) :
      v ⬝ᵥ ((∑ i, u i • ((B i).transpose * B i)) + s • (D.transpose * D)).mulVec w =
        (∑ i, u i * ((B i).mulVec v ⬝ᵥ (B i).mulVec w)) +
          s * (D.mulVec v ⬝ᵥ D.mulVec w) := by
    simp [Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sum, dotProduct_smul, hb]
  have h₁ := he x z l k
  have h₂ := he y t k l
  rw [hx, dotProduct_zero] at h₁
  rw [hy, dotProduct_zero, dotProduct_comm (D.mulVec k) (D.mulVec l)] at h₂
  have hc (i : σ) : (B i).mulVec k ⬝ᵥ (B i).mulVec l =
      (B i).mulVec l ⬝ᵥ (B i).mulVec k := dotProduct_comm _ _
  simp only [hc] at h₂
  simp only [sub_mul, Finset.sum_sub_distrib]
  linarith

-- Test whether the polynomial kernel vector can be obtained directly
-- over a domain rather than clearing denominators in its fraction field.
example {R n : Type} [CommRing R] [IsDomain R] [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (h : M.det = 0) : ∃ v ≠ 0, M.mulVec v = 0 := by
  exact?



end Problem
