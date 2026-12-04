```lean
open scoped Polynomial

theorem irreducible_fibers_of_generic_polynomial_chart
    {k R ι : Type*} [Field k] [IsAlgClosed k] [CommRing R] [IsDomain R]
    (b : k[X] →+* R) (E : MvPolynomial ι (k[X]) →+* R)
    (hC : ∀ p : k[X], E (MvPolynomial.C p) = b p)
    (hinj : Function.Injective E)
    (hproper : ∀ a : k, ¬ IsUnit (b (Polynomial.X - Polynomial.C a)))
    (hclear : ∀ z : R, ∃ d : k[X], d ≠ 0 ∧ b d * z ∈ Set.range E)
    (a : k) : Irreducible (b (Polynomial.X - Polynomial.C a)) := by
  classical
  have hb : Function.Injective b := by
    intro u v huv
    have H := hinj ((hC u).trans (huv.trans (hC v).symm))
    simpa using congrArg (fun p : MvPolynomial ι (k[X]) => p.coeff 0) H
  have hn (c : k) : b (Polynomial.X - Polynomial.C c) ≠ 0 := by
    intro h
    exact Polynomial.X_sub_C_ne_zero c (hb (h.trans (map_zero b).symm))

  -- A rational function of the base parameter that belongs to R is polynomial.
  let sat (d : k[X]) : Prop :=
    ∀ (z : R) (v : k[X]), b d * z = b v → z ∈ Set.range b
  have satUnit (d : k[X]) (hd : IsUnit d) : sat d := by
    obtain ⟨u, rfl⟩ := hd
    intro z v h
    refine ⟨(↑(u⁻¹) : k[X]) * v, ?_⟩
    rw [map_mul, ← h, ← mul_assoc, ← map_mul] <;> simp
  have satMul (d e : k[X]) (hd : sat d) (he : sat e) : sat (d * e) := by
    intro z v h
    rw [map_mul, mul_assoc] at h
    obtain ⟨u, hu⟩ := hd (b e * z) v h
    exact he z u hu.symm
  have satLin (c : k) : sat (Polynomial.X - Polynomial.C c) := by
    intro z v h
    obtain ⟨q, hq⟩ :
        Polynomial.X - Polynomial.C c ∣ v - Polynomial.C (v.eval c) := by
      apply Polynomial.dvd_iff_isRoot.mpr
      change (v - Polynomial.C (v.eval c)).eval c = 0
      simp
    have H := congrArg b hq
    rw [map_sub, map_mul] at H
    have hdiv : b (Polynomial.X - Polynomial.C c) ∣ b (Polynomial.C (v.eval c)) :=
      ⟨z - b q, by rw [mul_sub, h, ← H, sub_sub_cancel]⟩
    have hv : v.eval c = 0 := by
      by_contra hv
      have hu : IsUnit (b (Polynomial.C (v.eval c))) :=
        ((isUnit_iff_ne_zero.mpr hv).map (Polynomial.C : k →+* k[X])).map b
      obtain ⟨y, hy⟩ := hdiv
      rw [hy] at hu
      exact hproper c (isUnit_of_mul_isUnit_left hu)
    rw [hv, map_zero, sub_zero] at hq
    rw [hq, map_mul] at h
    exact ⟨q, (mul_left_cancel₀ (hn c) h).symm⟩
  have satAll (d : k[X]) (hd : d ≠ 0) : sat d := by
    have prod (s : Multiset k) :
        sat ((s.map (fun c => Polynomial.X - Polynomial.C c)).prod) := by
      induction s using Multiset.induction_on with
      | empty => simpa using satUnit 1 isUnit_one
      | cons c s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons]
        exact satMul _ _ (satLin c) ih
    have hu : IsUnit (Polynomial.C d.leadingCoeff) :=
      (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hd)).map Polynomial.C
    rw [(IsAlgClosed.splits d).eq_prod_roots]
    exact satMul _ _ (satUnit _ hu) (prod _)

  -- Clearing denominators puts a factorization in the polynomial chart,
  -- where total degree forces both factors to come from the base.
  have factor {g h : R} {f : k[X]} (hf : f ≠ 0) (hgh : g * h = b f) :
      g ∈ Set.range b := by
    obtain ⟨d, hd, P, hP⟩ := hclear g
    obtain ⟨e, he, Q, hQ⟩ := hclear h
    have hprod : P * Q = MvPolynomial.C (d * e * f) := by
      apply hinj
      calc
        E (P * Q) = (b d * g) * (b e * h) := by rw [map_mul, hP, hQ]
        _ = (b d * b e) * (g * h) := by ring
        _ = E (MvPolynomial.C (d * e * f)) := by rw [hgh, hC, map_mul, map_mul]
    have hnPQ : P * Q ≠ 0 := by
      rw [hprod]
      simpa using mul_ne_zero (mul_ne_zero hd he) hf
    have hnP : P ≠ 0 := fun hz => hnPQ (by rw [hz, zero_mul])
    have hnQ : Q ≠ 0 := fun hz => hnPQ (by rw [hz, mul_zero])
    have H := congrArg MvPolynomial.totalDegree hprod
    rw [MvPolynomial.totalDegree_mul_of_isDomain hnP hnQ, MvPolynomial.totalDegree_C] at H
    have hPc : P = MvPolynomial.C (P.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
    exact satAll d hd g (P.coeff 0) (hP.symm.trans ((congrArg E hPc).trans (hC _)))

  refine irreducible_iff.mpr ⟨hproper a, ?_⟩
  intro g h hgh
  have hf := Polynomial.X_sub_C_ne_zero a
  obtain ⟨u, hu⟩ := factor hf hgh.symm
  obtain ⟨v, hv⟩ := factor hf ((mul_comm h g).trans hgh.symm)
  have he : Polynomial.X - Polynomial.C a = u * v := by
    apply hb
    rwa [map_mul, hu, hv]
  have hi : Irreducible (Polynomial.X - Polynomial.C a) := by
    first
    | exact Polynomial.irreducible_X_sub_C a
    | exact (Polynomial.prime_X_sub_C a).irreducible
    | apply Polynomial.irreducible_of_natDegree_eq_one; simp
  rcases hi.isUnit_or_isUnit he with h | h
  · exact Or.inl (hu ▸ h.map b)
  · exact Or.inr (hv ▸ h.map b)
```
