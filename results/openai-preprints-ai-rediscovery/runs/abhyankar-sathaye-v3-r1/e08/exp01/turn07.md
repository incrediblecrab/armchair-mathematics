```lean
open scoped Polynomial

theorem chart_denominator_normal_form {A R : Type*}
    [CommRing A] [IsDomain A] [IsNoetherianRing A] [CommRing R] [IsDomain R]
    (E : A[X] →+* R) (hinj : Function.Injective E)
    (hdetect : ∀ d : A[X], Irreducible d → ¬ IsUnit (d.eval 0) →
      ∀ p : A[X], E d ∣ E p → d ∣ p)
    (s : A[X]) (hs : s ≠ 0) :
    ∃ g : A[X], (1 + Polynomial.X * g) ∣ s ∧
      ∀ r : R, (∃ p, E p = E s * r) →
        ∃ q, E q = E (1 + Polynomial.X * g) * r := by
  have strip : ∀ t : A[X], t ≠ 0 → ∃ v : A[X],
      v ∣ t ∧ IsUnit (v.eval 0) ∧
      ∀ r : R, (∃ p, E p = E t * r) → ∃ q, E q = E v * r := by
    intro t
    induction t using WfDvdMonoid.induction_on_irreducible with
    | zero =>
      intro h
      exact (h rfl).elim
    | unit t ht =>
      intro _
      exact ⟨t, dvd_rfl, ht.map (Polynomial.evalRingHom (0 : A)), fun _ h => h⟩
    | mul t i _ hi ih =>
      intro hn
      obtain ⟨v, hvt, hv, hstrip⟩ := ih (fun h => hn (by simp [h]))
      by_cases hu : IsUnit (i.eval 0)
      · refine ⟨i * v, mul_dvd_mul_left i hvt,
          by rw [Polynomial.eval_mul]; exact hu.mul hv, ?_⟩
        intro r ⟨p, hp⟩
        have h : E p = E t * (E i * r) := by rw [hp, map_mul]; ring
        obtain ⟨q, hq⟩ := hstrip (E i * r) ⟨p, h⟩
        exact ⟨q, by rw [hq, map_mul]; ring⟩
      · refine ⟨v, hvt.trans (dvd_mul_left t i), hv, ?_⟩
        intro r ⟨p, hp⟩
        have h : E p = E i * (E t * r) := by simpa only [map_mul, mul_assoc] using hp
        obtain ⟨q, hq⟩ := hdetect i hi hu p ⟨_, h⟩
        rw [hq, map_mul] at h
        have hne : E i ≠ 0 := fun hz => hi.ne_zero (hinj (hz.trans (map_zero E).symm))
        exact hstrip r ⟨q, mul_left_cancel₀ hne h⟩
  obtain ⟨v, hvs, hv, hstrip⟩ := strip s hs
  obtain ⟨c, hc⟩ : v.eval 0 ∣ 1 := hv.dvd
  let D := v * Polynomial.C c
  have hd0 : D.eval 0 = 1 := by
    simpa only [D, Polynomial.eval_mul, Polynomial.eval_C] using hc.symm
  have hcoeff : D.coeff 0 = 1 := by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      zero_mul, zero_add, hd0] using
        congrArg (Polynomial.eval (0 : A)) (Polynomial.X_mul_divX_add D)
  have he : 1 + Polynomial.X * D.divX = D := by
    rw [add_comm]
    simpa only [hcoeff, map_one] using Polynomial.X_mul_divX_add D
  have hdv : D ∣ v := by
    refine ⟨Polynomial.C (v.eval 0), ?_⟩
    change v = (v * Polynomial.C c) * Polynomial.C (v.eval 0)
    rw [mul_assoc, ← map_mul, mul_comm c, ← hc, map_one, mul_one]
  refine ⟨D.divX, he.symm ▸ hdv.trans hvs, ?_⟩
  intro r hr
  obtain ⟨q, hq⟩ := hstrip r hr
  refine ⟨q * Polynomial.C c, ?_⟩
  rw [he, map_mul, hq]
  change E v * r * E (Polynomial.C c) = E (v * Polynomial.C c) * r
  rw [map_mul]
  ring

theorem chart_disjoint_factor_failure {A : Type*} [CommRing A]
    (g : A[X]) (hg : ¬ IsUnit g) (h0 : g.eval 0 = 1) :
    ∃ E : (A[X])[X] →ₐ[A[X]] (A[X])[X],
      (∀ p, (E p).map (Polynomial.evalRingHom (0 : A)) =
        p.map (Polynomial.evalRingHom (0 : A))) ∧
      E (Polynomial.C g) ∣ E Polynomial.X ∧
      ¬ Polynomial.C g ∣ (Polynomial.X : (A[X])[X]) := by
  let E : (A[X])[X] →ₐ[A[X]] (A[X])[X] :=
    Polynomial.aeval (Polynomial.C g * Polynomial.X : (A[X])[X])
  have eC (a : A[X]) : E (Polynomial.C a) = Polynomial.C a := E.commutes a
  have eX : E Polynomial.X = Polynomial.C g * Polynomial.X := Polynomial.aeval_X _
  have hfg : Polynomial.evalRingHom (0 : A) g = 1 := h0
  refine ⟨E, ?_, ?_, ?_⟩
  · intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, Polynomial.map_add, hp, hq]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, eC, eX, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, hfg, map_one, one_mul]
  · rw [eC, eX]
    exact dvd_mul_right _ _
  · intro hd
    exact hg (isUnit_of_dvd_one (by
      simpa using (Polynomial.C_dvd_iff_dvd_coeff.mp hd) 1))

theorem chart_polynomial_fiber_section {k R ι : Type*}
    [CommRing k] [CommRing R] [Algebra k R] (F : R)
    (e : (R ⧸ Ideal.span {F}) ≃ₐ[k] MvPolynomial ι k) :
    ∃ b : MvPolynomial ι k →ₐ[k] R,
      ∀ a, e (Ideal.Quotient.mk (Ideal.span {F}) (b a)) = a := by
  classical
  let ρ := e.toAlgHom.comp (Ideal.Quotient.mkₐ k (Ideal.span {F}))
  have hρ : Function.Surjective ρ :=
    e.surjective.comp (Ideal.Quotient.mkₐ_surjective k (Ideal.span {F}))
  choose x hx using fun i : ι => hρ (MvPolynomial.X i)
  let b : MvPolynomial ι k →ₐ[k] R := MvPolynomial.aeval x
  have hb (i : ι) : b (MvPolynomial.X i) = x i := MvPolynomial.aeval_X _ _
  have split : ρ.comp b = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change ρ (b (MvPolynomial.X i)) = MvPolynomial.X i
    rw [hb, hx]
  exact ⟨b, fun a => DFunLike.congr_fun split a⟩
```
