```lean
namespace PhamReduced

open MvPolynomial

universe u

variable {k : Type u} [Field k] [CharZero k]

abbrev R (k : Type u) [Field k] := MvPolynomial (Fin 3) k

noncomputable def H (k : Type u) [Field k] (a b c : ℕ) : R k :=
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
    simp only [mul_one, mul_zero, add_zero, show a + 1 + 1 = a + 2 by omega]
  have xnot : ¬ x ∣ H k a b c := by
    rintro ⟨r, hr⟩
    let pt : Fin 3 → k := ![0, 1, 0]
    have hx : eval pt x = 0 := eval_X _
    have hy : eval pt y = 1 := eval_X _
    have hz : eval pt z = 0 := eval_X _
    have he := congrArg (eval pt) hr
    change eval pt (x^(a+2) + y^(b+2) + z^(c+2)) = eval pt (x*r) at he
    simp only [map_add, map_pow, map_mul, hx, hy, hz, zero_pow (by omega : a+2 ≠ 0),
      zero_pow (by omega : c+2 ≠ 0), one_pow, zero_add, add_zero, zero_mul] at he
    exact one_ne_zero he
  have factor (t : R k) : t ≠ 0 → ¬ IsUnit t → ∃ q, Irreducible q ∧ q ∣ t := by
    induction t using WfDvdMonoid.induction_on_irreducible with
    | zero => intro h; exact (h rfl).elim
    | unit t ht => intro _ h; exact (h ht).elim
    | mul t q ht hq ih => exact fun _ _ => ⟨q, hq, dvd_mul_right q t⟩
  intro t ht
  by_contra htunit
  have hH0 : H k a b c ≠ 0 := fun h => xnot (h ▸ dvd_zero x)
  have ht0 : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_mul, zero_dvd_iff] at ht
    exact hH0 ht
  obtain ⟨q, hqi, hqt⟩ := factor t ht0 htunit
  have hq2 := (mul_dvd_mul hqt hqt).trans ht
  have hqd := dvd_deriv_of_square_dvd d hq2
  rw [dH] at hqd
  have hc : IsUnit (((a+2 : ℕ) : R k)) := by
    have hu := (isUnit_iff_ne_zero.mpr (by exact_mod_cast (show a+2 ≠ 0 by omega) :
      ((a+2 : ℕ) : k) ≠ 0)).map (C (σ := Fin 3))
    simpa only [map_natCast] using hu
  have hor : q ∣ ((a+2 : ℕ) : R k) ∨ q ∣ x^(a+1) := by
    first | exact hqi.prime.dvd_mul.mp hqd | exact hqi.prime.dvd_or_dvd hqd
  have hpow := hor.resolve_left (fun h => hqi.not_isUnit (isUnit_of_dvd_unit h hc))
  obtain ⟨v, hv⟩ := hqi.prime.dvd_of_dvd_pow hpow
  have hxirr : Irreducible x := prime_X.irreducible
  have hvu := (hxirr.isUnit_or_isUnit hv).resolve_left hqi.not_isUnit
  have hxq : x ∣ q := by
    obtain ⟨l, hl⟩ := hvu
    refine ⟨↑l⁻¹, ?_⟩
    rw [hv, ← hl, mul_assoc]
    simp
  exact xnot (hxq.trans ((dvd_mul_right q q).trans hq2))

theorem detecting_prime (F p : R k) (hF : Squarefree F) (hp : ¬ F ∣ p) :
    ∃ J : Ideal (R k), J.IsPrime ∧ F ∈ J ∧ p ∉ J := by
  classical
  let I : Ideal (R k) := Ideal.span {F}
  have hr : p ∉ I.radical := by
    rintro ⟨n, hn⟩
    exact hp (hF.isRadical _ _ (Ideal.mem_span_singleton.mp hn))
  by_contra no
  apply hr
  rw [Ideal.radical_eq_sInf]
  have aux (J : Ideal (R k)) (h : I ≤ J ∧ J.IsPrime) : p ∈ J := by
    by_contra hpJ
    exact no ⟨J, h.2, h.1 (Ideal.subset_span (Set.mem_singleton F)), hpJ⟩
  first
  | exact fun J hJ => aux J hJ
  | exact Ideal.mem_sInf.mpr (fun J hJ => aux J hJ)

theorem field_detects (F : R k) (hF : Squarefree F)
    (v : R k ⧸ Ideal.span {F}) (hv : v ≠ 0) :
    ∃ (K : Type u) (_ : Field K) (_ : CharZero K)
      (f : (R k ⧸ Ideal.span {F}) →+* K), f v ≠ 0 := by
  classical
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨J, hJ, hFJ, hpJ⟩ := detecting_prime F p hF
    (fun h => hv (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)))
  letI : J.IsPrime := hJ
  let B := R k ⧸ J
  let K := FractionRing B
  let g := algebraMap B K
  let π := Ideal.Quotient.mk J
  let emb : k →+* K := (g.comp π).comp MvPolynomial.C
  letI : CharZero K := ⟨by
    intro m n h
    apply (Nat.cast_injective (R := k))
    apply emb.injective
    simpa only [map_natCast] using h⟩
  have hzero : (g.comp π) F = 0 := by
    change g (π F) = 0
    rw [show π F = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hFJ, map_zero]
  let f := Ideal.Quotient.lift (Ideal.span {F}) (g.comp π) (by
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, hzero, zero_mul])
  refine ⟨K, inferInstance, inferInstance, f, ?_⟩
  change g (π p) ≠ 0
  intro hz
  have h := (IsFractionRing.injective B K) (hz.trans (map_zero g).symm)
  exact hpJ (Ideal.Quotient.eq_zero_iff_mem.mp h)

end PhamReduced
```
