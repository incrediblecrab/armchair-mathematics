```lean
namespace RussellJacobian

open Polynomial

theorem no_square_plus_cube_parameter (p q : Polynomial ℂ)
    (h : p ^ 2 + q ^ 3 = Polynomial.X) : False := by
  let F : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ := Polynomial.aeval (Polynomial.X ^ 6)
  have degF (r : Polynomial ℂ) : (F r).natDegree = r.natDegree * 6 := by
    change (r.comp (Polynomial.X ^ 6)).natDegree = _
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
  have he : (F p) ^ 2 + (F q) ^ 3 = Polynomial.X ^ 6 := by
    simpa [F] using congrArg F h
  have hp : F p ≠ 0 := by
    intro hz
    have hh : (F q) ^ 3 = Polynomial.X ^ 6 := by simpa [hz] using he
    have hd := congrArg Polynomial.natDegree hh
    simp only [Polynomial.natDegree_pow, degF, Polynomial.natDegree_X] at hd
    omega
  have hq : F q ≠ 0 := by
    intro hz
    have hh : (F p) ^ 2 = Polynomial.X ^ 6 := by simpa [hz] using he
    have hd := congrArg Polynomial.natDegree hh
    simp only [Polynomial.natDegree_pow, degF, Polynomial.natDegree_X] at hd
    omega
  have hcop : IsCoprime p q := by
    refine ⟨Polynomial.C (2 : ℂ) * derivative p,
      Polynomial.C (3 : ℂ) * q * derivative q, ?_⟩
    calc
      _ = derivative (p ^ 2 + q ^ 3) := by
        simp [Polynomial.derivative_pow] <;> ring
      _ = 1 := by rw [h, Polynomial.derivative_X]
  obtain ⟨a, b, hab⟩ := hcop
  have hcopF : IsCoprime (F p) (F q) :=
    ⟨F a, F b, by simpa using congrArg F hab⟩
  have ht := Polynomial.flt_catalan (k := ℂ) (p := 2) (q := 3) (r := 6)
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
    hp hq (Polynomial.X_ne_zero (R := ℂ)) hcopF
    (u := 1) (v := 1) (w := -1) one_ne_zero one_ne_zero (by norm_num)
    (by
      simp only [map_one, map_neg, one_mul, neg_one_mul]
      linear_combination he)
  simpa using ht.2.2

theorem russell_section_identity (w : Polynomial ℂ) :
    -w + (-w)^2 * (2-w) + (1-w)^2 + (w-1)^3 = 0 := by ring

theorem cusp_factor_obstructs_chart {R S : Type} [CommRing R] [Algebra ℂ R]
    [CommRing S] [Algebra ℂ S] (x : R)
    (sectionMap : R →ₐ[ℂ] Polynomial ℂ) (hx : sectionMap x = -Polynomial.X)
    (e : R ≃ₐ[ℂ] S) (a b : S) (h : e x = -(a ^ 2 + b ^ 3)) : False := by
  let G := sectionMap.comp e.symm.toAlgHom
  apply no_square_plus_cube_parameter (G a) (G b)
  have hh := congrArg G h
  change sectionMap (e.symm (e x)) = G (-(a ^ 2 + b ^ 3)) at hh
  simp only [e.symm_apply_apply, hx, map_neg, map_add, map_pow] at hh
  exact neg_inj.mp hh.symm

theorem elliptic_no_polynomial_primitive (v : Polynomial ℂ) :
    Polynomial.C (12 : ℂ) * (1 - Polynomial.X^3) * derivative v -
      Polynomial.C (18 : ℂ) * Polynomial.X^2 * v ≠ 1 := by
  intro h
  by_cases hv : v = 0
  · subst v
    simpa using h
  let n := v.natDegree
  have hd : (derivative v).natDegree < n + 2 := by
    have hh := Polynomial.natDegree_derivative_le (p := v)
    dsimp [n]
    omega
  have heuler (j : ℕ) :
      (Polynomial.X * derivative v).coeff j = v.coeff j * (j : ℂ) := by
    cases j with
    | zero => simp
    | succ k =>
      simpa [Polynomial.coeff_derivative] using
        (Polynomial.coeff_X_pow_mul (derivative v) 1 k)
  have he : Polynomial.C (12 : ℂ) * derivative v -
      Polynomial.X^2 * (Polynomial.C (12 : ℂ) * (Polynomial.X * derivative v) +
        Polynomial.C (18 : ℂ) * v) = 1 := by
    linear_combination h
  have hone : (1 : Polynomial ℂ).coeff (n + 2) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by simp)
  have ht := congrArg (fun p : Polynomial ℂ => p.coeff (n + 2)) he
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul,
    Polynomial.coeff_add, heuler, Polynomial.coeff_eq_zero_of_natDegree_lt hd, hone,
    mul_zero, zero_sub, neg_eq_zero] at ht
  have hl : v.coeff n ≠ 0 := by
    simpa only [n, Polynomial.coeff_natDegree] using (Polynomial.leadingCoeff_ne_zero.mpr hv)
  have hm : 12 * (n : ℂ) + 18 ≠ 0 := by
    exact_mod_cast (show 12 * n + 18 ≠ 0 by omega)
  apply mul_ne_zero hl hm
  linear_combination ht

end RussellJacobian
```
