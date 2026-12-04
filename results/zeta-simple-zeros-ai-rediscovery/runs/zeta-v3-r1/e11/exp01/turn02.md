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
    Complex.ofReal (U.eval r) -
      Complex.ofReal c * Complex.I * Complex.ofReal (V.eval r) ≠ 0 := by
  intro hz
  have hU : U.eval r = 0 := by
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.re hz
  have hV : c * V.eval r = 0 := by
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.im hz
  exact not_both_zero h r ⟨hU, (mul_eq_zero.mp hV).resolve_left hc.ne'⟩

theorem gcd_reduction (P : ℝ[X]) (hP : P ≠ 0) :
    ∃ U V : ℝ[X], P = EuclideanDomain.gcd P P.derivative * U ∧
      P.derivative = EuclideanDomain.gcd P P.derivative * V ∧ IsCoprime U V := by
  let D := EuclideanDomain.gcd P P.derivative
  obtain ⟨U, hU⟩ : D ∣ P := EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨V, hV⟩ : D ∣ P.derivative := EuclideanDomain.gcd_dvd_right _ _
  have hD : D ≠ 0 := by
    intro hz
    exact hP (by rw [hU, hz, zero_mul])
  let a := EuclideanDomain.gcdA P P.derivative
  let b := EuclideanDomain.gcdB P P.derivative
  have hbez : D = P * a + P.derivative * b := EuclideanDomain.gcd_eq_gcd_ab _ _
  refine ⟨U, V, hU, hV, a, b, ?_⟩
  apply mul_left_cancel₀ hD
  calc
    D * (a * U + b * V) = (D * U) * a + (D * V) * b := by ring
    _ = P * a + P.derivative * b := by rw [← hU, ← hV]
    _ = D := hbez.symm
    _ = D * 1 := (mul_one D).symm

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

theorem reduced_values {P A D U V : ℝ[X]} {r : ℝ} (m : ℕ)
    (hfac : P = (X - C r) ^ (m + 1) * A) (hA : A.eval r ≠ 0)
    (hU : P = D * U) (hV : P.derivative = D * V) (hcop : IsCoprime U V) :
    U.eval r = 0 ∧ V.eval r = ((m : ℝ) + 1) * U.derivative.eval r ∧
      U.derivative.eval r ≠ 0 := by
  have hd : P.derivative = (X - C r) ^ m *
      (C ((m : ℝ) + 1) * A + (X - C r) * A.derivative) := by
    rw [hfac, derivative_mul, derivative_pow]
    simp [pow_succ] <;> ring
  have hcross : P.derivative * U = P * V := by
    calc
      P.derivative * U = (D * V) * U := congrArg (· * U) hV
      _ = (D * U) * V := by ring
      _ = P * V := congrArg (· * V) hU.symm
  apply residual_at_root m hA hcop
  apply mul_left_cancel₀ (pow_ne_zero m (Polynomial.X_sub_C_ne_zero r))
  calc
    _ = P.derivative * U := by rw [hd]; ring
    _ = P * V := hcross
    _ = _ := by rw [hfac, pow_succ]; ring

end DerivativePencil
```
