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
    (p : ι → Polynomial ℝ) (s : Polynomial ℝ)
    (H : ∑ i, (p i)^2 = X^(2*n) * s) :
    ∑ i, ((p i).coeff n)^2 = s.eval 0 := by
  classical
  induction n generalizing p with
  | zero =>
    have he := congrArg (evalRingHom (0 : ℝ)) H
    have he' : ∑ i, ((p i).eval 0)^2 = s.eval 0 := by simpa using he
    have hc (q : Polynomial ℝ) : q.eval 0 = q.coeff 0 := by exact?
    simpa only [hc] using he'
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
    have hsum : ∑ i, (q i)^2 = X^(2*n) * s := by
      apply mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_ne_zero (R := ℝ)))
      calc
        X^2 * ∑ i, (q i)^2 = ∑ i, (p i)^2 := by
          simp only [Finset.mul_sum, hq, mul_pow]
        _ = X^2 * (X^(2*n) * s) := by
          rw [H, Nat.mul_succ, pow_add]
          ring
    simpa only [hq, Polynomial.coeff_X_mul] using
      (show ∑ i, ((p i).coeff (n+1))^2 = s.eval 0 from by
        simpa only [hq, Polynomial.coeff_X_mul] using ih q hsum)

def vamosCubic (c : Fin 10 → ℝ) (x y z : ℝ) : ℝ :=
  c 0*x^3 + c 1*y^3 + c 2*z^3 +
  c 3*x^2*y + c 4*y^2*x + c 5*x^2*z + c 6*z^2*x +
  c 7*y^2*z + c 8*z^2*y + c 9*x*y*z

noncomputable def vamosRadial (p : MvPolynomial (Fin 3) ℝ) (x y z : ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i : Fin 3 => Polynomial.C (![x,y,z] i) * Polynomial.X) p

set_option maxHeartbeats 1200000 in
theorem vamos_radial_cubic (p : MvPolynomial (Fin 3) ℝ) :
    ∃ c : Fin 10 → ℝ, ∀ x y z : ℝ,
      (vamosRadial p x y z).coeff 3 = vamosCubic c x y z := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    have H (x y z : ℝ) :
        vamosRadial (MvPolynomial.monomial d r) x y z =
          Polynomial.C (r*x^(d 0)*y^(d 1)*z^(d 2)) *
            Polynomial.X^(d 0+d 1+d 2) := by
      rw [vamosRadial, MvPolynomial.eval₂_monomial,
        Finsupp.prod_fintype _ _ (by intro; simp), Fin.prod_univ_three]
      simp [mul_pow, pow_add, mul_assoc, mul_left_comm, mul_comm]
    by_cases h : d 0+d 1+d 2=3
    · let t (i j k : ℕ) : ℝ := if d 0=i ∧ d 1=j ∧ d 2=k then r else 0
      refine ⟨![t 3 0 0,t 0 3 0,t 0 0 3,t 2 1 0,t 1 2 0,
        t 2 0 1,t 1 0 2,t 0 2 1,t 0 1 2,t 1 1 1], ?_⟩
      intro x y z
      rw [H, Polynomial.coeff_C_mul_X_pow, if_pos h.symm]
      generalize h₀ : d 0 = i at h
      generalize h₁ : d 1 = j at h
      generalize h₂ : d 2 = k at h
      have hi : i ≤ 3 := by omega
      have hj : j ≤ 3 := by omega
      have hk : k ≤ 3 := by omega
      interval_cases i <;> interval_cases j <;> interval_cases k <;> norm_num at h
      all_goals simp [vamosCubic, t, h₀, h₁, h₂] <;> ring
    · refine ⟨0, ?_⟩
      intro x y z
      rw [H, Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm h)]
      simp [vamosCubic]
  | add p q hp hq =>
    obtain ⟨c,hc⟩ := hp
    obtain ⟨d,hd⟩ := hq
    refine ⟨c+d, ?_⟩
    intro x y z
    have h : vamosRadial (p+q) x y z = vamosRadial p x y z + vamosRadial q x y z :=
      map_add (MvPolynomial.eval₂Hom Polynomial.C
        (fun i : Fin 3 => Polynomial.C (![x,y,z] i) * Polynomial.X)) p q
    rw [h, Polynomial.coeff_add, hc, hd]
    simp only [vamosCubic, Pi.add_apply]
    ring



end Problem
