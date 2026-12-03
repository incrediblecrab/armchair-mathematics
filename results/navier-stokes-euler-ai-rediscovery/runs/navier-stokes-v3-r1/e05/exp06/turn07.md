```lean
open scoped BigOperators

-- A is the Fourier Jacobian in an orthonormal frame with third axis ξ/|ξ|.
-- Differentiating ξ · W = 0 gives the three frame hypotheses below.
theorem rms_solenoidal_square (A : Matrix (Fin 3) (Fin 3) ℝ) (r k u v : ℝ)
    (hu : u = -r * A 0 2) (hv : v = -r * A 1 2) (hn : A 2 2 = 0) :
    (∑ i, ∑ j, (A i j)^2) + (k^2*r^2 - 5*k)*(u^2 + v^2)
      - ((Matrix.trace A)^2 - Matrix.trace (A*A))
      + k*(3*(u^2 + v^2) + 2*r*(u*A 2 0 + v*A 2 1)) =
    (A 2 0 + k*r*u + A 0 2)^2 + (A 2 1 + k*r*v + A 1 2)^2
      + (A 0 0 - A 1 1)^2 + (A 0 1 + A 1 0)^2 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_succ, hu, hv, hn] <;> ring

-- With ĝ = (2π)⁻³ ∫ exp(-ix·ξ)g(x)dx, Cauchy--Schwarz gives
-- (∫ |ĝ|/|ξ|)² ≤ (k E + D/k)/(4π) for every k > 0.
theorem rms_fourier_tail_product {ν E D : ℝ} (hν : 0 < ν) (hE : 0 < E)
    (h : ∀ k : ℝ, 0 < k → 4*Real.pi*(ν/4)^2 ≤ k*E + D/k) :
    Real.pi^2 * ν^4 ≤ 64*E*D := by
  let k := Real.pi * ν^2 / (8*E)
  have hk : 0 < k := by dsimp [k]; positivity
  have hbal : k*E = Real.pi*ν^2/8 := by
    dsimp [k]
    field_simp [hE.ne'] <;> ring
  have hlin := h k hk
  rw [hbal] at hlin
  have hd : Real.pi*ν^2/8 ≤ D/k := by nlinarith only [hlin]
  have hprod := mul_le_mul_of_nonneg_right ((le_div_iff₀ hk).mp hd) hE.le
  rw [mul_assoc, hbal] at hprod
  nlinarith only [hprod]
```
