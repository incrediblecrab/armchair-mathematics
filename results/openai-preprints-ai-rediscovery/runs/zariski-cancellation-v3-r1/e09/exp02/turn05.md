```lean
namespace FivefoldTests

theorem cylinder_of_five_coordinates {A : Type} [CommRing A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ) :
    Nonempty (Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin 6) ℂ) :=
  ⟨(Polynomial.mapAlgEquiv e).trans (MvPolynomial.finSuccEquiv ℂ 5).symm⟩

private theorem pole_coeff {K : Type*} [CommRing K] (n : ℕ) (f : Polynomial K) :
    ((Polynomial.X : Polynomial K) ^ (n + 1) * f).coeff n = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (Polynomial.X : Polynomial K) (n + 1), mul_assoc]
    simpa using ih

abbrev Plane := Polynomial (Polynomial ℂ)

theorem cleared_mixed_pole (m n : ℕ) (f g : Plane) :
    Polynomial.C ((Polynomial.X : Polynomial ℂ) ^ m) * Polynomial.X ^ n ≠
      Polynomial.C ((Polynomial.X : Polynomial ℂ) ^ (m + 1)) * f +
        Polynomial.X ^ (n + 1) * g := by
  intro h
  have he := congrArg (fun z : Plane => (z.coeff n).coeff m) h
  simpa [Polynomial.coeff_C_mul, pole_coeff] using he

-- Restrict to t = -1, p = q = 0. On this punctured plane the
-- two transitions are -1/(ab) and 1/(a²b).
theorem restricted_cocycle_test {K : Type*} [Field K]
    (e : Plane →+* K) (hinj : Function.Injective e) :
    let a := e (Polynomial.C (Polynomial.X : Polynomial ℂ))
    let b := e (Polynomial.X : Plane)
    a * ((-1 : K) / (a*b)) = -1 / b ∧
      ∀ (m n : ℕ) (f g : Plane),
        a * ((1 : K) / (a^2*b)) ≠ e f / a^m + e g / b^n := by
  let A : Plane := Polynomial.C (Polynomial.X : Polynomial ℂ)
  let B : Plane := Polynomial.X
  let a := e A
  let b := e B
  have ha : a ≠ 0 := by
    intro hz
    have hh : A = 0 := hinj (hz.trans e.map_zero.symm)
    simpa [A] using hh
  have hb : b ≠ 0 := by
    intro hz
    have hh : B = 0 := hinj (hz.trans e.map_zero.symm)
    simpa [B] using hh
  change a * ((-1 : K) / (a*b)) = -1 / b ∧
    ∀ (m n : ℕ) (f g : Plane), a * ((1 : K) / (a^2*b)) ≠ e f / a^m + e g / b^n
  constructor
  · field_simp [ha, hb] <;> ring
  · intro m n f g h
    have hs : (1 : K) / (a*b) = e f / a^m + e g / b^n := by
      calc
        _ = a * (1 / (a^2*b)) := by field_simp [ha, hb] <;> ring
        _ = _ := h
    have he : a^m * b^n = a^(m+1) * (b * e g) + b^(n+1) * (a * e f) := by
      calc
        _ = (1 / (a*b)) * (a^(m+1) * b^(n+1)) := by
          rw [pow_succ a m, pow_succ b n]
          field_simp [ha, hb] <;> ring
        _ = (e f / a^m + e g / b^n) * (a^(m+1) * b^(n+1)) :=
          congrArg (fun k : K => k * (a^(m+1) * b^(n+1))) hs
        _ = _ := by
          rw [pow_succ a m, pow_succ b n]
          field_simp [ha, hb] <;> ring
    apply cleared_mixed_pole m n (B*g) (A*f)
    apply hinj
    simpa only [map_pow, map_mul, map_add] using he

end FivefoldTests
```
