```lean
namespace PhamReduced

open MvPolynomial

variable {k : Type*} [Field k] [CharZero k]

abbrev R (k : Type*) [Field k] := MvPolynomial (Fin 3) k

noncomputable def H (k : Type*) [Field k] (a b c : ℕ) : R k :=
  X 0 ^ (a+2) + X 1 ^ (b+2) + X 2 ^ (c+2)

private theorem deriv_pow {A : Type*} [CommRing A] [Algebra k A]
    (D : Derivation k A A) (x : A) (m : ℕ) :
    D (x ^ (m+1)) = ((m+1 : ℕ) : A) * x^m * D x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ x (m+1), D.leibniz]
    change x^(m+1) * D x + x * D (x^(m+1)) =
      ((m+1+1 : ℕ) : A) * x^(m+1) * D x
    rw [ih, pow_succ x m]
    push_cast
    ring

private theorem dvd_deriv_of_square_dvd {A : Type*} [CommRing A] [Algebra k A]
    (D : Derivation k A A) {q p : A} (h : q*q ∣ p) : q ∣ D p := by
  obtain ⟨r, rfl⟩ := h
  refine ⟨q * D r + 2 * r * D q, ?_⟩
  rw [D.leibniz, D.leibniz]
  change q*q*D r + r*(q * D q + q * D q) = _
  ring

theorem squarefree_pham (a b c : ℕ) : Squarefree (H k a b c) := by
  classical
  let x : R k := X 0
  let y : R k := X 1
  let z : R k := X 2
  let d : Derivation k (R k) (R k) := pderiv (0 : Fin 3)
  have dx : d x = 1 := by simp [d, x]
  have dy : d y = 0 := by norm_num [d, y, MvPolynomial.pderiv_X]
  have dz : d z = 0 := by norm_num [d, z, MvPolynomial.pderiv_X]
  have dH : d (H k a b c) = ((a+2 : ℕ) : R k) * x^(a+1) := by
    change d (x^(a+2) + y^(b+2) + z^(c+2)) = _
    rw [map_add, map_add, deriv_pow d x (a+1), deriv_pow d y (b+1),
      deriv_pow d z (c+1), dx, dy, dz]
    simp
  have xnot : ¬ x ∣ H k a b c := by
    rintro ⟨r, hr⟩
    let pt : Fin 3 → k := ![0, 1, 0]
    have hx : eval pt x = 0 := eval_X _ _
    have hy : eval pt y = 1 := eval_X _ _
    have hz : eval pt z = 0 := eval_X _ _
    have he := congrArg (eval pt) hr
    change eval pt (x^(a+2) + y^(b+2) + z^(c+2)) = eval pt (x*r) at he
    simp only [map_add, map_pow, map_mul, hx, hy, hz, zero_pow (by omega : a+2 ≠ 0),
      zero_pow (by omega : c+2 ≠ 0), one_pow, zero_add, add_zero, zero_mul] at he
    exact one_ne_zero he
  intro t ht
  by_contra htunit
  have hH0 : H k a b c ≠ 0 := fun h => xnot (h ▸ dvd_zero x)
  have ht0 : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_mul, zero_dvd_iff] at ht
    exact hH0 ht
  obtain ⟨q, hqi, hqt⟩ := exists_irreducible_factor htunit ht0
  have hq2 := (mul_dvd_mul hqt hqt).trans ht
  have hqd := dvd_deriv_of_square_dvd d hq2
  rw [dH] at hqd
  have hc : IsUnit (((a+2 : ℕ) : R k)) := by
    have hu := (isUnit_iff_ne_zero.mpr (by exact_mod_cast (show a+2 ≠ 0 by omega) :
      ((a+2 : ℕ) : k) ≠ 0)).map (C (σ := Fin 3))
    simpa only [map_natCast] using hu
  have hpow : q ∣ x^(a+1) :=
    (hqi.prime.dvd_mul.mp hqd).resolve_left (fun h => hqi.not_isUnit (isUnit_of_dvd_unit h hc))
  have hqx : q ∣ x := hqi.prime.dvd_of_dvd_pow hpow
  obtain ⟨v, hv⟩ := hqx
  have hxirr : Irreducible x := prime_X.irreducible
  have hvu := (hxirr.isUnit_or_isUnit hv).resolve_left hqi.not_isUnit
  have hxq : x ∣ q := by
    obtain ⟨l, hl⟩ := hvu
    refine ⟨↑l⁻¹, ?_⟩
    rw [hv, ← hl, mul_assoc]
    simp
  exact xnot (hxq.trans ((dvd_mul_right q q).trans hq2))

end PhamReduced

#check Ideal.radical_eq_sInf
#check Ideal.radical_eq_sInf_isPrime
#check Ideal.radical_span_singleton
#check Ideal.isRadical_span_singleton
#check Ideal.isRadical_iff_quotient_reduced
#check Ideal.Quotient.isReduced_iff
#check IsRadical
#check Squarefree.isRadical
#check IsFractionRing.injective
#check RingHom.charZero
#check CharZero.of_injective_algebraMap
#check exists_irreducible_factor
#check Prime.dvd_of_dvd_pow
```
