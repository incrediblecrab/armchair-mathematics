```lean
theorem graph_clear_denominators {R : Type} [CommRing R] (a b : R) (D : Polynomial R) :
    ∃ (n : ℕ) (c : R), ∀ (K : Type) [Field K] (f : R →+* K), f a ≠ 0 →
      D.eval₂ f (-(f b) / f a) * (f a) ^ n = f c := by
  induction D using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨n, c, hc⟩ := hp
    obtain ⟨m, d, hd⟩ := hq
    refine ⟨n + m, c * a ^ m + d * a ^ n, ?_⟩
    intro K _ f ha
    simp only [Polynomial.eval₂_add, map_add, map_mul, map_pow, pow_add]
    rw [← hc K f ha, ← hd K f ha]
    ring
  | monomial n r =>
    refine ⟨n, r * (-b) ^ n, ?_⟩
    intro K _ f ha
    simp only [Polynomial.eval₂_monomial, map_mul, map_pow, map_neg, div_pow]
    field_simp [ha]

#check MvPolynomial.funext_set
#check Polynomial.C_dvd_iff_dvd_coeff
#check Polynomial.dvd_iff_isRoot
#check Polynomial.eval_map
#check IsFractionRing.injective

example {R : Type} [CommRing R] [IsDomain R] {a b : R} (hab : IsRelPrime a b) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).IsPrimitive := by
  intro r hr
  apply hab
  · simpa [Polynomial.coeff_add] using (Polynomial.C_dvd_iff_dvd_coeff.mp hr 1)
  · simpa [Polynomial.coeff_add] using (Polynomial.C_dvd_iff_dvd_coeff.mp hr 0)

example {R : Type} [CommRing R] [IsDomain R] [NormalizedGCDMonoid R]
    {p q : Polynomial R} (hp : p.IsPrimitive)
    (h : p.map (algebraMap R (FractionRing R)) ∣ q.map (algebraMap R (FractionRing R))) :
    p ∣ q := by
  exact?
```
