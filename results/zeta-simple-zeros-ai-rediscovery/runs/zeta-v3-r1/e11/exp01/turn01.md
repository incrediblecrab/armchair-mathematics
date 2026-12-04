```lean
namespace DerivativePencil

open Polynomial

theorem not_both_zero {U V : ℝ[X]} (h : IsCoprime U V) (r : ℝ) :
    ¬ (U.eval r = 0 ∧ V.eval r = 0) := by
  obtain ⟨A, B, hAB⟩ := h
  rintro ⟨hU, hV⟩
  have he := congrArg (Polynomial.eval r) hAB
  simp [hU, hV] at he

theorem reduced_pencil_ne_zero {U V : ℝ[X]} (h : IsCoprime U V)
    {c : ℝ} (hc : 0 < c) (r : ℝ) :
    (U.eval r : ℂ) - (c : ℂ) * Complex.I * (V.eval r : ℂ) ≠ 0 := by
  intro hz
  have hU : U.eval r = 0 := by
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.re hz
  have hV : c * V.eval r = 0 := by
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.im hz
  exact not_both_zero h r ⟨hU, (mul_eq_zero.mp hV).resolve_left hc.ne'⟩

theorem residual_at_root {A U V : ℝ[X]} {r : ℝ} (m : ℕ)
    (hA : A.eval r ≠ 0) (hcop : IsCoprime U V)
    (hlog : (C ((m : ℝ) + 1) * A + (X - C r) * derivative A) * U =
      ((X - C r) * A) * V) :
    U.eval r = 0 ∧ V.eval r = ((m : ℝ) + 1) * U.derivative.eval r ∧
      U.derivative.eval r ≠ 0 := by
  have he : (((m : ℝ) + 1) * A.eval r) * U.eval r = 0 := by
    simpa using congrArg (Polynomial.eval r) hlog
  have hU := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by positivity) hA)
  have hd : (((m : ℝ) + 1) * A.eval r) * U.derivative.eval r =
      A.eval r * V.eval r := by
    simpa [derivative_mul, hU] using
      congrArg (fun p : ℝ[X] => p.derivative.eval r) hlog
  have hV : V.eval r = ((m : ℝ) + 1) * U.derivative.eval r := by
    apply mul_left_cancel₀ hA
    linear_combination -hd
  refine ⟨hU, hV, ?_⟩
  intro hvan
  exact not_both_zero hcop r ⟨hU, by rw [hV, hvan, mul_zero]⟩

#check Polynomial.derivative_pow
#check Polynomial.pow_rootMultiplicity_dvd
#check EuclideanDomain.gcd_eq_gcd_ab

end DerivativePencil
```
