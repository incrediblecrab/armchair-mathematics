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


noncomputable def vamosRadial (p : MvPolynomial (Fin 3) ℝ) (x y z : ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i : Fin 3 => Polynomial.C (![x,y,z] i) * Polynomial.X) p

theorem vamos_radial_add (p q : MvPolynomial (Fin 3) ℝ) (x y z : ℝ) :
    vamosRadial (p+q) x y z = vamosRadial p x y z + vamosRadial q x y z :=
  map_add (MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 3 => Polynomial.C (![x,y,z] i) * Polynomial.X)) p q

theorem vamos_radial_monomial (d : Fin 3 →₀ ℕ) (r x y z : ℝ) :
    vamosRadial (MvPolynomial.monomial d r) x y z =
      Polynomial.C (r*x^(d 0)*y^(d 1)*z^(d 2)) *
        Polynomial.X^(d 0+d 1+d 2) := by
  classical
  rw [vamosRadial, MvPolynomial.eval₂_monomial,
    Finsupp.prod_fintype _ _ (by intro; simp), Fin.prod_univ_three]
  change Polynomial.C r *
    (((Polynomial.C x * Polynomial.X)^(d 0) *
      (Polynomial.C y * Polynomial.X)^(d 1)) *
      (Polynomial.C z * Polynomial.X)^(d 2)) = _
  simp only [mul_pow, pow_add, map_mul, map_pow] <;> ring

theorem vamos_radial_eval (p : MvPolynomial (Fin 3) ℝ) (x y z t : ℝ) :
    (vamosRadial p x y z).eval t = MvPolynomial.eval ![x*t,y*t,z*t] p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [vamos_radial_monomial]
    change _ = MvPolynomial.eval₂ (RingHom.id ℝ) ![x*t,y*t,z*t] (MvPolynomial.monomial d r)
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (by intro; simp),
      Fin.prod_univ_three]
    change _ = r * (((x*t)^(d 0) * (y*t)^(d 1)) * (z*t)^(d 2))
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, mul_pow, pow_add] <;> ring
  | add p q hp hq =>
    rw [vamos_radial_add, Polynomial.eval_add, map_add, hp, hq]

def vamosCubic (c : Fin 10 → ℝ) (x y z : ℝ) : ℝ :=
  c 0*x^3 + c 1*y^3 + c 2*z^3 +
  c 3*x^2*y + c 4*y^2*x + c 5*x^2*z + c 6*z^2*x +
  c 7*y^2*z + c 8*z^2*y + c 9*x*y*z

set_option maxHeartbeats 1200000 in
theorem vamos_radial_cubic (p : MvPolynomial (Fin 3) ℝ) :
    ∃ c : Fin 10 → ℝ, ∀ x y z : ℝ,
      (vamosRadial p x y z).coeff 3 = vamosCubic c x y z := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    by_cases h : d 0+d 1+d 2=3
    · let t (i j k : ℕ) : ℝ := if d 0=i ∧ d 1=j ∧ d 2=k then r else 0
      refine ⟨![t 3 0 0,t 0 3 0,t 0 0 3,t 2 1 0,t 1 2 0,
        t 2 0 1,t 1 0 2,t 0 2 1,t 0 1 2,t 1 1 1], ?_⟩
      intro x y z
      rw [vamos_radial_monomial, Polynomial.coeff_C_mul_X_pow, if_pos h.symm]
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
      rw [vamos_radial_monomial, Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm h)]
      simp [vamosCubic]
  | add p q hp hq =>
    obtain ⟨c,hc⟩ := hp
    obtain ⟨d,hd⟩ := hq
    refine ⟨c+d, ?_⟩
    intro x y z
    rw [vamos_radial_add, Polynomial.coeff_add, hc, hd]
    simp only [vamosCubic, Pi.add_apply]
    ring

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
    simpa only [← Polynomial.coeff_zero_eq_eval_zero] using he'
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
    simpa only [hq, Polynomial.coeff_X_mul] using ih q hsum

def vamosTernaryDelta (x y z : ℝ) : ℝ :=
  (x^2*(y+z) + y^2*(x+z) + z^2*(x+y) + 4*x*y*z)^2 -
    x*y*z*(x+y+z)*(z^2 + 4*(x*y+x*z+y*z))

theorem vamos_extract_tangent {ι : Type} [Fintype ι]
    (d q : ι → ℝ) (c e : ℝ)
    (h : ∀ t : ℝ, ∑ i, (t * d i + t^2 * q i)^2 = c*t^2 + e*t^4) :
    ∑ i, (d i)^2 = c := by
  have H (i : ι) : 12 * (d i)^2 =
      12 * (1 * d i + (1:ℝ)^2 * q i)^2 +
      4 * ((-1) * d i + (-1:ℝ)^2 * q i)^2 -
      (2 * d i + (2:ℝ)^2 * q i)^2 := by ring
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => H i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h] at hs
  linarith

theorem vamos_cubic_scale_zero {ι : Type} [Fintype ι]
    (c : ι → Fin 10 → ℝ) (s : ℝ)
    (H : ∀ x y z : ℝ, ∑ i, (vamosCubic (c i) x y z)^2 = vamosTernaryDelta x y z * s) :
    s = 0 := by
  classical
  have point (x y z : ℝ) (h : vamosTernaryDelta x y z = 0) (i : ι) :
      vamosCubic (c i) x y z = 0 := by
    have hle := Finset.single_le_sum (f := fun j => (vamosCubic (c j) x y z)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [H, h, zero_mul] at hle
    nlinarith
  have zeroes (i : ι) : c i 0 = 0 ∧ c i 1 = 0 ∧ c i 2 = 0 := by
    have h₀ := point 1 0 0 (by norm_num [vamosTernaryDelta]) i
    have h₁ := point 0 1 0 (by norm_num [vamosTernaryDelta]) i
    have h₂ := point 0 0 1 (by norm_num [vamosTernaryDelta]) i
    simpa [vamosCubic] using And.intro h₀ (And.intro h₁ h₂)
  have pairs (i : ι) : c i 4 = c i 3 ∧ c i 6 = c i 5 ∧ c i 8 = c i 7 := by
    obtain ⟨h₀,h₁,h₂⟩ := zeroes i
    have h₃ := point 1 (-1) 0 (by norm_num [vamosTernaryDelta]) i
    have h₅ := point 1 0 (-1) (by norm_num [vamosTernaryDelta]) i
    have h₇ := point 0 1 (-1) (by norm_num [vamosTernaryDelta]) i
    norm_num [vamosCubic,h₀,h₁,h₂] at h₃ h₅ h₇
    exact ⟨by linarith, by linarith, by linarith⟩
  have red (i : ι) (x y z : ℝ) : vamosCubic (c i) x y z =
      x*y*(x+y)*c i 3 + x*z*(x+z)*c i 5 + y*z*(y+z)*c i 7 + x*y*z*c i 9 := by
    obtain ⟨h₀,h₁,h₂⟩ := zeroes i
    obtain ⟨h₄,h₆,h₈⟩ := pairs i
    simp only [vamosCubic,h₀,h₁,h₂,h₄,h₆,h₈]
    ring
  have tangent (j k : Fin 10) (a b : ℝ) (X Y Z : ℝ → ℝ)
      (hc : ∀ i t, vamosCubic (c i) (X t) (Y t) (Z t) =
        t*(c i j-c i k) + t^2*(c i j+c i k-c i 9))
      (hl : ∀ t, vamosTernaryDelta (X t) (Y t) (Z t) * s = a*t^2 + b*t^4) :
      ∑ i, (c i j-c i k)^2 = a := by
    apply vamos_extract_tangent (fun i => c i j-c i k) (fun i => c i j+c i k-c i 9) a b
    intro t
    simpa only [hc, hl] using H (X t) (Y t) (Z t)
  have h₁ := tangent 3 5 0 s (fun _ => 1) id Neg.neg
    (by intro i t; rw [red]; dsimp; ring)
    (by intro t; unfold vamosTernaryDelta; dsimp; ring)
  have h₂ := tangent 3 7 0 s id (fun _ => 1) Neg.neg
    (by intro i t; rw [red]; dsimp; ring)
    (by intro t; unfold vamosTernaryDelta; dsimp; ring)
  have h₃ := tangent 5 7 s 0 id Neg.neg (fun _ => 1)
    (by intro i t; rw [red]; dsimp; ring)
    (by intro t; unfold vamosTernaryDelta; dsimp; ring)
  have eqs (j k : Fin 10) (hz : ∑ i, (c i j-c i k)^2 = 0) (i : ι) : c i j = c i k := by
    have hle := Finset.single_le_sum (f := fun v => (c v j-c v k)^2)
      (fun v _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hz] at hle
    nlinarith [sq_nonneg (c i j-c i k)]
  have he (i : ι) : c i 5 = c i 7 := (eqs 3 5 h₁ i).symm.trans (eqs 3 7 h₂ i)
  simpa [he] using h₃.symm

-- No polynomial multiplier nonvanishing at the origin can repair this SOS obstruction.
theorem vamos_sos_multiplier_vanishes {ι : Type} [Fintype ι]
    (p : ι → MvPolynomial (Fin 3) ℝ) (s : MvPolynomial (Fin 3) ℝ)
    (H : ∀ x y z : ℝ, ∑ i, (MvPolynomial.eval ![x,y,z] (p i))^2 =
      vamosTernaryDelta x y z * MvPolynomial.eval ![x,y,z] s) :
    MvPolynomial.eval ![0,0,0] s = 0 := by
  classical
  choose c hc using fun i => vamos_radial_cubic (p i)
  apply vamos_cubic_scale_zero c
  intro x y z
  have hline : ∑ i, (vamosRadial (p i) x y z)^2 =
      Polynomial.X^(2*3) * (Polynomial.C (vamosTernaryDelta x y z) * vamosRadial s x y z) := by
    apply Polynomial.funext
    intro t
    change (Polynomial.evalRingHom t) _ = (Polynomial.evalRingHom t) _
    simp only [map_sum, map_pow, map_mul]
    change (∑ i, ((vamosRadial (p i) x y z).eval t)^2) =
      (Polynomial.eval t (Polynomial.X : Polynomial ℝ))^(2*3) *
        ((Polynomial.C (vamosTernaryDelta x y z)).eval t * (vamosRadial s x y z).eval t)
    simp only [Polynomial.eval_X, Polynomial.eval_C, vamos_radial_eval]
    have hr : vamosTernaryDelta (x*t) (y*t) (z*t) = t^(2*3) * vamosTernaryDelta x y z := by
      unfold vamosTernaryDelta
      ring
    rw [H, hr, mul_assoc]
  have he := vamos_radial_sos_coeff 3 (fun i => vamosRadial (p i) x y z) _ hline
  simpa only [hc, Polynomial.eval_mul, Polynomial.eval_C, vamos_radial_eval, mul_zero] using he



end Problem
