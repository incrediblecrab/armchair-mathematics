```lean
theorem isCoordinate_of_generic_free_algebra_curve
    {n : ℕ} {K R : Type*} [Field K] [Algebra ℂ K] [CommRing R] [Nontrivial R]
    [Algebra (Polynomial K) R] [Module.Free (Polynomial K) R]
    (F : MvPolynomial (Fin (n + 1)) ℂ)
    (e : (MvPolynomial (Fin (n + 1)) ℂ ⧸ Ideal.span {F}) ≃ₐ[ℂ]
      MvPolynomial (Fin n) ℂ)
    (s : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (hs : ∀ b, e (Ideal.Quotient.mk (Ideal.span {F}) (s b)) = b)
    (j : MvPolynomial (Fin n) ℂ →ₐ[ℂ] K) (hj : Function.Injective j)
    (γ : MvPolynomial (Fin (n + 1)) ℂ →+* R)
    (hγs : ∀ b, γ (s b) = algebraMap (Polynomial K) R (Polynomial.C (j b)))
    (f : Polynomial K) (hf : 0 < f.natDegree)
    (hγF : γ F = algebraMap (Polynomial K) R f) :
    IsCoordinate (n + 1) F := by
  classical
  let A := MvPolynomial (Fin (n + 1)) ℂ
  let B := MvPolynomial (Fin n) ℂ
  let π : A →ₐ[ℂ] B := e.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {F}))
  have πs (b : B) : π (s b) = b := hs b
  have πF : π F = 0 := by
    have hz : Ideal.Quotient.mk (Ideal.span {F}) F = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    change e (Ideal.Quotient.mk (Ideal.span {F}) F) = 0
    rw [hz, map_zero]
  have hsplit (z : A) : ∃ w : A, z - s (π z) = F * w := by
    have hq : Ideal.Quotient.mk (Ideal.span {F}) z =
        Ideal.Quotient.mk (Ideal.span {F}) (s (π z)) :=
      e.injective (hs (π z)).symm
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq)
  have hamb : 0 < F.totalDegree := by
    have hQ : QuotientIsPolynomialRing (n + 1) F := ⟨e⟩
    first
    | exact _root_.Problem.Problem.quotientPolynomial_totalDegree_pos
        (n := n + 1) (by omega) hQ
    | exact _root_.Problem.quotientPolynomial_totalDegree_pos
        (n := n + 1) (by omega) hQ
  have hF : F ≠ 0 := by
    intro h
    simp [h] at hamb
  have hf0 : f ≠ 0 := by
    intro h
    simp [h] at hf

  -- A diagonal coefficient of the regular representation fixes scalars,
  -- even when the free algebra has no polynomial-valued algebra point.
  let v := Module.Free.chooseBasis (Polynomial K) R
  obtain ⟨i, _hi⟩ : ∃ i, v.repr (1 : R) i ≠ 0 := by
    by_contra! h
    apply one_ne_zero (α := R)
    apply v.repr.injective
    apply Finsupp.ext
    intro k
    simpa only [map_zero, Finsupp.zero_apply] using h k
  let L (r : R) : Polynomial K := v.repr (r * v i) i
  have Lsub (r t : R) : L (r - t) = L r - L t := by
    simp [L, sub_mul, Finsupp.sub_apply]
  have Lmul (p : Polynomial K) (r : R) :
      L (algebraMap (Polynomial K) R p * r) = p * L r := by
    change v.repr ((algebraMap (Polynomial K) R p * r) * v i) i =
      p * v.repr (r * v i) i
    calc
      _ = v.repr (p • (r * v i)) i := by rw [Algebra.smul_def, mul_assoc]
      _ = _ := by simp [Finsupp.smul_apply, smul_eq_mul]
  have L1 : L 1 = 1 := by simp [L]
  have LC (p : Polynomial K) : L (algebraMap (Polynomial K) R p) = p := by
    simpa only [mul_one, L1] using Lmul p 1

  let t (z : A) := L (γ z)
  have rel (z w : A) (hw : z - s (π z) = F * w) :
      t z - Polynomial.C (j (π z)) = f * t w := by
    have hh := congrArg γ hw
    rw [map_sub, map_mul, hγs, hγF] at hh
    simpa only [t, Lsub, LC, Lmul] using congrArg L hh
  have drop (z w : A) (hw : z - s (π z) = F * w) (hn : t w ≠ 0) :
      (t w).natDegree < (t z).natDegree := by
    have hle := Polynomial.natDegree_sub_le (t z) (Polynomial.C (j (π z)))
    rw [Polynomial.natDegree_C, Nat.max_zero, rel z w hw,
      Polynomial.natDegree_mul hf0 hn] at hle
    omega
  have kerProbe (m : ℕ) : ∀ z : A, z.totalDegree < m → t z = 0 → z = 0 := by
    induction m with
    | zero =>
      intro z hz
      omega
    | succ m ih =>
      intro z hz htz
      obtain ⟨w, hw⟩ := hsplit z
      have htw : t w = 0 := by
        by_contra hn
        have hlt := drop z w hw hn
        simp [htz] at hlt
      have hh := rel z w hw
      simp only [htz, htw, mul_zero, zero_sub, neg_eq_zero] at hh
      have hc : j (π z) = 0 := by
        simpa using congrArg (fun q : Polynomial K => q.coeff 0) hh
      have hc' : π z = 0 := hj (by simpa only [map_zero] using hc)
      rw [hc', map_zero, sub_zero] at hw
      by_cases hw0 : w = 0
      · simpa only [hw0, mul_zero] using hw
      have ht := congrArg MvPolynomial.totalDegree hw
      rw [MvPolynomial.totalDegree_mul_of_isDomain hF hw0] at ht
      exact (hw0 (ih w (by omega) htw)).elim

  let E : Polynomial B →ₐ[ℂ] A :=
    { toRingHom := Polynomial.eval₂RingHom s.toRingHom F
      commutes' := fun c => by
        change Polynomial.eval₂ s.toRingHom F (Polynomial.C (algebraMap ℂ B c)) =
          algebraMap ℂ A c
        rw [Polynomial.eval₂_C]
        exact s.commutes c }
  have EC (c : B) : E (Polynomial.C c) = s c := by
    change Polynomial.eval₂ s.toRingHom F (Polynomial.C c) = s c
    simp
  have EX : E Polynomial.X = F := by
    change Polynomial.eval₂ s.toRingHom F Polynomial.X = F
    simp
  have expand (d : ℕ) : ∀ z : A, (t z).natDegree < d →
      ∃ p : Polynomial B, E p = z := by
    induction d with
    | zero =>
      intro z hz
      omega
    | succ d ih =>
      intro z hz
      obtain ⟨w, hw⟩ := hsplit z
      by_cases htw : t w = 0
      · have hw0 := kerProbe _ w (Nat.lt_succ_self _) htw
        rw [hw0, mul_zero, sub_eq_zero] at hw
        exact ⟨Polynomial.C (π z), (EC _).trans hw.symm⟩
      have hlt := drop z w hw htw
      obtain ⟨p, hp⟩ := ih w (by omega)
      refine ⟨Polynomial.C (π z) + Polynomial.X * p, ?_⟩
      rw [map_add, map_mul, EC, EX, hp, ← hw]
      abel
  have kerE (d : ℕ) : ∀ p : Polynomial B, p.natDegree < d → E p = 0 → p = 0 := by
    induction d with
    | zero =>
      intro p hp
      omega
    | succ d ih =>
      intro p hp he
      have hdec := Polynomial.divX_mul_X_add p
      have hh : E p.divX * F + s (p.coeff 0) = 0 := calc
        _ = E (p.divX * Polynomial.X + Polynomial.C (p.coeff 0)) := by
          rw [map_add, map_mul, EC, EX]
        _ = 0 := (congrArg E hdec).trans he
      have hc : p.coeff 0 = 0 := by
        simpa only [map_add, map_mul, πF, πs, mul_zero, zero_add, map_zero] using
          congrArg π hh
      by_cases hd : p.natDegree = 0
      · exact (Polynomial.eq_C_of_natDegree_eq_zero hd).trans (by rw [hc, map_zero])
      have hw : E p.divX = 0 := by
        rw [hc, map_zero, add_zero] at hh
        exact (mul_eq_zero.mp hh).resolve_right hF
      have hlt : p.divX.natDegree < d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        omega
      simpa only [ih _ hlt hw, hc, zero_mul, map_zero, add_zero] using hdec.symm
  have hinj : Function.Injective E := by
    intro p q hpq
    apply sub_eq_zero.mp
    apply kerE _ _ (Nat.lt_succ_self _)
    rw [map_sub, hpq, sub_self]
  have hsur : Function.Surjective E := fun z => expand _ z (Nat.lt_succ_self _)
  refine ⟨(MvPolynomial.finSuccEquiv ℂ n).trans
    (AlgEquiv.ofBijective E ⟨hinj, hsur⟩), (0 : Fin (n + 1)), ?_⟩
  change E ((MvPolynomial.finSuccEquiv ℂ n) (MvPolynomial.X (0 : Fin (n + 1)))) = F
  exact (congrArg E (MvPolynomial.finSuccEquiv_X_zero ..)).trans EX
```
