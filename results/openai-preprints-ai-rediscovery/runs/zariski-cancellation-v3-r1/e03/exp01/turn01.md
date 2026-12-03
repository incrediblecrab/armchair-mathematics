```lean
open Polynomial in
private theorem descent_chain
    {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    (δ : Derivation B R R) (h : R) (hδ : δ h = 1) (F : Polynomial B) :
    δ (aeval h F) = aeval h (derivative F) := by
  let good := fun G : Polynomial B => δ (aeval h G) = aeval h (derivative G)
  have hc (b : B) : good (C b) := by simp [good]
  have hx : good X := by simp [good, hδ]
  have hm {G H : Polynomial B} (hg : good G) (hh : good H) : good (G * H) := by
    dsimp only [good] at *
    rw [map_mul, Derivation.leibniz, hg, hh, derivative_mul]
    simp [smul_eq_mul, mul_comm, add_comm]
  have hpow (k : ℕ) : good (X ^ k) := by
    induction k with
    | zero => simpa using hc 1
    | succ k ih => simpa [pow_succ] using hm ih hx
  induction F using Polynomial.induction_on' with
  | add G H hg hh => simp [hg, hh]
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial]
    exact hm (hc b) (hpow n)

open Polynomial in
private theorem descent_origin
    {B R : Type*} [CommRing B] [CommRing R] [Algebra B R]
    (o : R →ₐ[B] B) (h : R) (ho : o h = 0) (F : Polynomial B) :
    o (aeval h F) = F.coeff 0 := by
  induction F using Polynomial.induction_on' with
  | add G H hg hh => simp [hg, hh]
  | monomial n b =>
    cases n <;> simp [← C_mul_X_pow_eq_monomial, ho]

#check Polynomial.coeff_derivative
#check Polynomial.C_dvd_iff_dvd_coeff
#check Derivation.map_algebraMap
#check IsUnit.dvd_mul_right
#check IsUnit.dvd_mul_left
#check mul_left_cancel₀
```
