```lean
open scoped Polynomial

theorem exists_affine_lift_independent_on_all_fibers
    {R : Type*} [CommRing R] [Algebra ℂ R]
    (ι : R →ₐ[ℂ] (ℂ[X])[X]) (w : R)
    (hw : ι w = Polynomial.C (Polynomial.X : ℂ[X]))
    (hprime : ∀ a : ℂ, (Ideal.span {w - algebraMap ℂ R a}).IsPrime)
    (hlift : ∃ v : R, (ι v).natDegree = 1) :
    ∃ v : R, (ι v).natDegree = 1 ∧ ∀ a : ℂ,
      Function.Injective
        (Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {w - algebraMap ℂ R a}) v) :
          ℂ[X] →ₐ[ℂ] (R ⧸ Ideal.span {w - algebraMap ℂ R a})) := by
  classical
  -- Minimize the degree in w of the slope, not the degree of the constant term.
  let L (j : ℕ) : Prop :=
    ∃ v : R, (ι v).natDegree = 1 ∧ ((ι v).coeff 1).natDegree = j
  have hex : ∃ j, L j := by
    obtain ⟨v, hv⟩ := hlift
    exact ⟨_, v, hv, rfl⟩
  obtain ⟨v, hv, hminv⟩ := Nat.find_spec hex
  refine ⟨v, hv, ?_⟩
  intro a
  let I : Ideal R := Ideal.span {w - algebraMap ℂ R a}
  let q := Ideal.Quotient.mkₐ ℂ I
  letI : IsDomain (R ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).mpr (hprime a)
  have hC (d : ℂ) : ι (algebraMap ℂ R d) = Polynomial.C (Polynomial.C d) :=
    ι.commutes d
  have hsep (d : ℂ) : q v ≠ algebraMap ℂ (R ⧸ I) d := by
    intro he
    have heq : Ideal.Quotient.mk I v = Ideal.Quotient.mk I (algebraMap ℂ R d) :=
      he.trans (q.commutes d).symm
    have hdvd : w - algebraMap ℂ R a ∣ v - algebraMap ℂ R d :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heq)
    obtain ⟨t, ht⟩ := hdvd
    have hpol : ι v - Polynomial.C (Polynomial.C d) =
        Polynomial.C (Polynomial.X - Polynomial.C a) * ι t := by
      simpa only [map_sub, map_mul, hw, hC] using congrArg ι ht
    have hcoeff : (ι v).coeff 1 = (Polynomial.X - Polynomial.C a) * (ι t).coeff 1 := by
      have h := congrArg (fun p : (ℂ[X])[X] => p.coeff 1) hpol
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul] at h
      simpa using h
    have hv0 : ι v ≠ 0 := by
      intro hz
      simp [hz] at hv
    have hv1 : (ι v).coeff 1 ≠ 0 := by
      rw [← hv]
      exact Polynomial.leadingCoeff_ne_zero.mpr hv0
    have ht1 : (ι t).coeff 1 ≠ 0 := fun hz => hv1 (by rw [hcoeff, hz, mul_zero])
    have ht0 : ι t ≠ 0 := by
      intro hz
      exact ht1 (by simp [hz])
    have hca : (Polynomial.C (Polynomial.X - Polynomial.C a) : (ℂ[X])[X]) ≠ 0 :=
      fun hz => Polynomial.X_sub_C_ne_zero a
        (Polynomial.C_injective (hz.trans (map_zero Polynomial.C).symm))
    have hle := Polynomial.natDegree_sub_le (ι v) (Polynomial.C (Polynomial.C d))
    rw [hpol, Polynomial.natDegree_mul hca ht0] at hle
    simp only [Polynomial.natDegree_C, zero_add, hv, Nat.max_zero] at hle
    have htdeg : (ι t).natDegree = 1 :=
      le_antisymm hle (Polynomial.le_natDegree_of_ne_zero ht1)
    have hmin := Nat.find_min' hex
      (show L ((ι t).coeff 1).natDegree from ⟨t, htdeg, rfl⟩)
    have hs := congrArg Polynomial.natDegree hcoeff
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) ht1,
      Polynomial.natDegree_X_sub_C] at hs
    omega
  change Function.Injective (Polynomial.aeval (q v) : ℂ[X] →ₐ[ℂ] (R ⧸ I))
  apply (injective_iff_map_eq_zero _).2
  intro p hp
  by_contra hp0
  have hlc : algebraMap ℂ (R ⧸ I) p.leadingCoeff ≠ 0 :=
    ((isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp0)).map
      (algebraMap ℂ (R ⧸ I))).ne_zero
  have hprod (s : Multiset ℂ) :
      Polynomial.aeval (q v) ((s.map (fun d => Polynomial.X - Polynomial.C d)).prod) ≠ 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons d s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub,
        Polynomial.aeval_X, Polynomial.aeval_C]
      exact mul_ne_zero (sub_ne_zero.mpr (hsep d)) ih
  rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, Polynomial.aeval_C] at hp
  exact (mul_ne_zero hlc (hprod p.roots)) hp
```
