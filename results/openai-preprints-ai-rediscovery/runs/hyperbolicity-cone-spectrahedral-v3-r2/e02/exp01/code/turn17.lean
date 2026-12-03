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


open Polynomial in
theorem vamos_radial_sos_coeff {ι : Type} [Fintype ι] (n : ℕ)
    (p : ι → Polynomial ℝ) (s : ℝ)
    (H : ∑ i, (p i)^2 = X^(2*n) * C s) :
    ∑ i, ((p i).coeff n)^2 = s := by
  classical
  induction n generalizing p with
  | zero =>
    have he := congrArg (evalRingHom (0 : ℝ)) H
    simpa [Polynomial.eval_zero] using he
  | succ n ih =>
    have he := congrArg (evalRingHom (0 : ℝ)) H
    have hz : ∑ i, ((p i).eval 0)^2 = 0 := by
      simpa [Nat.mul_succ, pow_add] using he
    have hd (i : ι) : (X : Polynomial ℝ) ∣ p i := by
      have hle := Finset.single_le_sum (f := fun j => ((p j).eval 0)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      rw [hz] at hle
      have hr : (p i).IsRoot 0 := by
        change (p i).eval 0 = 0
        nlinarith
      simpa using Polynomial.dvd_iff_isRoot.mpr hr
    choose q hq using hd
    have hsum : ∑ i, (q i)^2 = X^(2*n) * C s := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_ne_zero (R := ℝ)))
      calc
        X^2 * ∑ i, (q i)^2 = ∑ i, (p i)^2 := by
          simp only [Finset.mul_sum, hq, mul_pow]
        _ = X^2 * (X^(2*n) * C s) := by
          rw [H, Nat.mul_succ, pow_add]
          ring
    simpa only [hq, Polynomial.coeff_X_mul] using
      (show ∑ i, ((p i).coeff (n+1))^2 = s from by
        simpa only [hq, Polynomial.coeff_X_mul] using ih q hsum)

#check MvPolynomial.induction_on'
#check MvPolynomial.eval₂_monomial
#check Finsupp.prod_fintype
#check Polynomial.coeff_C_mul_X_pow
#check Polynomial.coeff_X_mul
#check MvPolynomial.eval₂Hom
#check Fin.prod_univ_three



end Problem
