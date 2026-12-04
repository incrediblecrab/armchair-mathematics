```lean
private theorem irreducible_of_clearing_prime_denominators
    {R B : Type*} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
    (i : R →+* B) (hi : Function.Injective i) (p : R) (hp : Prime p)
    (hnu : ¬ IsUnit (i p))
    (hclear : ∀ b : B, ∃ (n : ℕ) (r : R), i r = i p ^ n * b) :
    Irreducible (i p) := by
  have h0 : i p ≠ 0 := fun h => hp.ne_zero (hi (h.trans (map_zero i).symm))
  refine ⟨hnu, ?_⟩
  intro u v huv
  have aux : ∀ k n m : ℕ, n + m = k → ∀ r t : R,
      i r = i p ^ n * u → i t = i p ^ m * v → IsUnit u ∨ IsUnit v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro n m hnm r t hr ht
      have he : r * t = p * p ^ (n + m) := by
        apply hi
        simp only [map_mul, map_pow, pow_add, hr, ht, huv]
        ring
      rcases hp.dvd_or_dvd (show p ∣ r * t from ⟨_, he⟩) with ⟨l, hl⟩ | ⟨l, hl⟩
      · cases n with
        | zero =>
          have hu : u = i p * i l := by simpa [hl] using hr.symm
          have h1 : 1 = i l * v := by
            apply mul_left_cancel₀ h0
            calc
              i p * 1 = i p := mul_one _
              _ = u * v := huv
              _ = i p * (i l * v) := by rw [hu, mul_assoc]
          exact Or.inr ⟨⟨v, i l, by simpa [mul_comm] using h1.symm, h1.symm⟩, rfl⟩
        | succ n =>
          have hh : i l = i p ^ n * u := by
            apply mul_left_cancel₀ h0
            simpa only [hl, map_mul, pow_succ', mul_assoc] using hr
          exact ih (n + m) (by omega) n m rfl l t hh ht
      · cases m with
        | zero =>
          have hv : v = i p * i l := by simpa [hl] using ht.symm
          have h1 : 1 = u * i l := by
            apply mul_left_cancel₀ h0
            calc
              i p * 1 = i p := mul_one _
              _ = u * v := huv
              _ = i p * (u * i l) := by rw [hv]; ring
          exact Or.inl ⟨⟨u, i l, h1.symm, by simpa [mul_comm] using h1.symm⟩, rfl⟩
        | succ m =>
          have hh : i l = i p ^ m * v := by
            apply mul_left_cancel₀ h0
            simpa only [hl, map_mul, pow_succ', mul_assoc] using ht
          exact ih (n + m) (by omega) n m rfl r l hr hh
  obtain ⟨n, r, hr⟩ := hclear u
  obtain ⟨m, t, ht⟩ := hclear v
  exact aux (n + m) n m rfl r t hr ht

/-- If a cylinder slice in `R[Y]` is `p^d Y + f`, then on its zero fiber
the image of `p` is either a unit or a prime. No part of `R` is assumed
fixed by the cylinder action: `e` is only a ring isomorphism. -/
theorem prime_on_fiber_of_prime_power_linear_slice
    {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid (Polynomial R)]
    (e : Polynomial A ≃+* Polynomial R) (p f : R) (hp : Prime p) (d : ℕ)
    (hs : e Polynomial.X = Polynomial.C (p ^ d) * Polynomial.X + Polynomial.C f)
    (hnu : ¬ IsUnit (Polynomial.constantCoeff (e.symm (Polynomial.C p)))) :
    Prime (Polynomial.constantCoeff (e.symm (Polynomial.C p))) := by
  let H : Polynomial R →+* A := Polynomial.constantCoeff.comp e.symm.toRingHom
  let i : R →+* A := H.comp Polynomial.C
  change ¬ IsUnit (i p) at hnu
  change Prime (i p)
  have section_eq (a : A) : H (e (Polynomial.C a)) = a := by
    change Polynomial.constantCoeff (e.symm (e (Polynomial.C a))) = a
    rw [e.symm_apply_apply]
    exact Polynomial.coeff_C_zero
  have hH : H (e Polynomial.X) = 0 := by
    change Polynomial.constantCoeff (e.symm (e Polynomial.X)) = 0
    rw [e.symm_apply_apply]
    exact Polynomial.coeff_X_zero
  have lin : i p ^ d * H Polynomial.X = -i f := by
    rw [hs, map_add, map_mul] at hH
    change i (p ^ d) * H Polynomial.X + i f = 0 at hH
    rw [map_pow] at hH
    linear_combination hH
  have hker (r : R) (hr : i r = 0) : r = 0 := by
    let z := e.symm (Polynomial.C r)
    have hz : z.coeff 0 = 0 := hr
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hz
    have he : Polynomial.C r = e Polynomial.X * e q := by
      calc
        Polynomial.C r = e z := (e.apply_symm_apply _).symm
        _ = _ := by rw [hq, map_mul]
    by_cases hq0 : e q = 0
    · apply Polynomial.C_injective
      rw [he, hq0, mul_zero, map_zero]
    have hs1 : (e Polynomial.X).coeff 1 ≠ 0 := by
      simp [hs, Polynomial.coeff_C_mul, hp.ne_zero]
    have hl := Polynomial.le_natDegree_of_ne_zero hs1
    have hnz : e Polynomial.X ≠ 0 := by
      intro hh
      simp [hh] at hs1
    have hn := congrArg Polynomial.natDegree he
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hnz hq0] at hn
    omega
  have hi : Function.Injective i := by
    intro r t h
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, h, sub_self]
  have clearPoly (q : Polynomial R) : ∃ (n : ℕ) (r : R), i r = i p ^ n * H q := by
    induction q using Polynomial.induction_on' with
    | add q t hq ht =>
      obtain ⟨n, r, hr⟩ := hq
      obtain ⟨m, b, hb⟩ := ht
      refine ⟨n + m, p ^ m * r + p ^ n * b, ?_⟩
      simp only [map_add, map_mul, map_pow, hr, hb, pow_add]
      ring
    | monomial n r =>
      refine ⟨d * n, r * (-f) ^ n, ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_neg, map_pow, pow_mul]
      change i r * (-i f) ^ n = (i p ^ d) ^ n * (i r * H Polynomial.X ^ n)
      rw [← lin, mul_pow]
      ring
  have hirr := irreducible_of_clearing_prime_denominators i hi p hp hnu
    (fun b => by simpa only [section_eq] using clearPoly (e (Polynomial.C b)))
  have hc : Irreducible (Polynomial.C (i p)) := by
    first
    | exact Polynomial.irreducible_C_iff.mpr hirr
    | exact Polynomial.irreducible_C.mpr hirr
    | exact?
  have he : Irreducible (e (Polynomial.C (i p))) := by
    refine ⟨fun hu => hc.not_isUnit ?_, ?_⟩
    · simpa using hu.map e.symm
    · intro a b hab
      have hh : Polynomial.C (i p) = e.symm a * e.symm b := by
        simpa using congrArg e.symm hab
      rcases hc.isUnit_or_isUnit hh with ha | hb
      · exact Or.inl (by simpa using ha.map e)
      · exact Or.inr (by simpa using hb.map e)
  let F : A →+* Polynomial R := e.toRingHom.comp Polynomial.C
  have hF (a : A) : H (F a) = a := section_eq a
  refine ⟨fun h => hp.ne_zero (hi (h.trans (map_zero i).symm)), hnu, ?_⟩
  intro b c hbc
  have hm : F (i p) ∣ F b * F c := by simpa only [map_mul] using map_dvd F hbc
  rcases he.prime.dvd_or_dvd hm with hb | hc'
  · exact Or.inl (by simpa only [hF] using map_dvd H hb)
  · exact Or.inr (by simpa only [hF] using map_dvd H hc')
```
