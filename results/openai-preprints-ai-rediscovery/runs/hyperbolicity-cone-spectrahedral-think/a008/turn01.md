```lean
theorem fiberwise_common_root_dvd {ι : Type}
    (s : ι → Set ℝ) (hs : ∀ i, (s i).Infinite)
    (p D : Polynomial (MvPolynomial ι ℝ)) (hp : Irreducible p)
    (hroot : ∀ x ∈ Set.univ.pi s, ∃ t : ℝ,
      p.eval₂ (MvPolynomial.eval x) t = 0 ∧
      D.eval₂ (MvPolynomial.eval x) t = 0) :
    p ∣ D := by
  classical
  let R := MvPolynomial ι ℝ
  let F := FractionRing R
  let f : R →+* F := algebraMap R F
  have hf : Function.Injective f := IsFractionRing.injective R F
  have hprim : p.IsPrimitive := by
    intro r hr
    obtain ⟨q, hq⟩ := hr
    rcases hp.isUnit_or_isUnit hq with hu | hu
    · simpa using hu.map (Polynomial.evalRingHom (0 : R))
    · have hr0 : r = 0 := by
        apply MvPolynomial.funext_set s hs
        intro x hx
        obtain ⟨t, hpt, _⟩ := hroot x hx
        have hn : q.eval₂ (MvPolynomial.eval x) t ≠ 0 :=
          (hu.map (Polynomial.eval₂RingHom (MvPolynomial.eval x) t)).ne_zero
        rw [hq, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hpt
        simpa only [map_zero] using (mul_eq_zero.mp hpt).resolve_right hn
      exact (hp.ne_zero (by simp [hq, hr0])).elim
  have hi : Irreducible (p.map f) := by
    first
    | exact (hprim.irreducible_iff_irreducible_map_fraction_map (K := F)).mp hp
    | exact (hprim.irreducible_iff_irreducible_map_fraction_map F).mp hp
    | exact?
  have clearDen (w : Polynomial F) :
      ∃ (a : R) (W : Polynomial R), a ≠ 0 ∧
        W.map f = Polynomial.C (f a) * w := by
    induction w using Polynomial.induction_on' with
    | add u v ih₁ ih₂ =>
      obtain ⟨a, U, ha, hU⟩ := ih₁
      obtain ⟨b, V, hb, hV⟩ := ih₂
      refine ⟨a * b, Polynomial.C b * U + Polynomial.C a * V,
        mul_ne_zero ha hb, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
        hU, hV, map_mul] <;> ring
    | monomial n c =>
      obtain ⟨v, hv⟩ := IsLocalization.surj (nonZeroDivisors R) c
      have hb : (v.2 : R) ≠ 0 := by
        first
        | exact nonZeroDivisors.ne_zero v.2.property
        | exact mem_nonZeroDivisors_iff_ne_zero.mp v.2.property
      have hc : f v.1 = f (v.2 : R) * c := by
        simpa only [f, mul_comm] using hv.symm
      refine ⟨v.2, Polynomial.monomial n v.1, hb, ?_⟩
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, hc, map_mul] <;> ring
  apply hprim.dvd_of_fraction_map_dvd_fraction_map (K := F)
  change p.map f ∣ D.map f
  by_contra hn
  have hrel : IsRelPrime (p.map f) (D.map f) := hi.isRelPrime_iff_not_dvd.mpr hn
  have hcop : IsCoprime (p.map f) (D.map f) := by
    first
    | exact hrel.isCoprime
    | exact isCoprime_iff_isRelPrime.mpr hrel
    | exact IsBezout.isCoprime_iff_isRelPrime.mpr hrel
    | exact?
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨a, U, ha, hU⟩ := clearDen u
  obtain ⟨b, V, hb, hV⟩ := clearDen v
  have hgeneric :
      (Polynomial.C b * U * p + Polynomial.C a * V * D).map f =
        (Polynomial.C (a * b)).map f := by
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hU, hV, map_mul]
    calc
      _ = Polynomial.C (f a) * Polynomial.C (f b) *
          (u * p.map f + v * D.map f) := by ring
      _ = _ := by rw [huv, mul_one]
  have hid : Polynomial.C b * U * p + Polynomial.C a * V * D =
      Polynomial.C (a * b) := by
    apply Polynomial.ext
    intro n
    apply hf
    simpa only [Polynomial.coeff_map] using
      congrArg (fun w : Polynomial F => w.coeff n) hgeneric
  have hab : a * b = (0 : R) := by
    apply MvPolynomial.funext_set s hs
    intro x hx
    obtain ⟨t, hpt, hDt⟩ := hroot x hx
    simpa only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      hpt, hDt, mul_zero, add_zero, map_zero] using
      congrArg (fun w : Polynomial R => w.eval₂ (MvPolynomial.eval x) t) hid.symm
  exact (mul_ne_zero ha hb) hab
```
