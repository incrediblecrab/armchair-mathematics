```lean
open scoped Polynomial
open MvPolynomial

abbrev MateRing (ι : Type*) := MvPolynomial ι ℂ[X]

noncomputable abbrev mateSpec {ι : Type*} (a : ℂ) :
    MateRing ι →+* MvPolynomial ι ℂ :=
  MvPolynomial.map (Polynomial.evalRingHom a)

theorem mateSpec_C {ι : Type*} (a : ℂ) (d : ℂ[X]) :
    mateSpec (ι := ι) a (C d) = C (d.eval a) := by simp [mateSpec]

theorem mateSpec_X {ι : Type*} (a : ℂ) (i : ι) :
    mateSpec a (X i) = X i := by simp [mateSpec]

noncomputable def mateFiber {ι κ : Type*} (θ : MateRing ι →ₐ[ℂ[X]] MateRing κ) (a : ℂ) :
    MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial κ ℂ :=
  aeval (fun i => mateSpec a (θ (X i)))

theorem mateFiber_natural {ι κ : Type*} (θ : MateRing ι →ₐ[ℂ[X]] MateRing κ)
    (a : ℂ) (p : MateRing ι) :
    mateFiber θ a (mateSpec a p) = mateSpec a (θ p) := by
  have hc (d : ℂ[X]) : θ (C d) = C d := θ.commutes d
  induction p using MvPolynomial.induction_on with
  | C d =>
    simp only [hc, mateSpec_C]
    exact (mateFiber θ a).commutes _
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, mateSpec_X]
    rw [show mateFiber θ a (X i) = mateSpec a (θ (X i)) from aeval_X _ _]

theorem mateSpec_zero_iff {ι : Type*} (a : ℂ) (p : MateRing ι) :
    mateSpec a p = 0 ↔ C (Polynomial.X - Polynomial.C a) ∣ p := by
  classical
  constructor
  · intro h
    rw [p.as_sum]
    apply Finset.dvd_sum
    intro m _
    have he := congrArg (fun v : MvPolynomial ι ℂ => v.coeff m) h
    have hr : (p.coeff m).IsRoot a := by
      simpa [Polynomial.IsRoot.def, mateSpec, MvPolynomial.coeff_map] using he
    obtain ⟨b, hb⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    refine ⟨monomial m b, ?_⟩
    change monomial m (p.coeff m) =
      monomial 0 (Polynomial.X - Polynomial.C a) * monomial m b
    rw [MvPolynomial.monomial_mul_monomial, zero_add, hb]
  · rintro ⟨b, hb⟩
    rw [hb, map_mul]
    simp [mateSpec]

theorem mate_cancel_one {ι κ : Type*} (θ : MateRing ι →ₐ[ℂ[X]] MateRing κ)
    (a : ℂ) (hinj : Function.Injective (mateFiber θ a)) (r : MateRing κ)
    (hr : C (Polynomial.X - Polynomial.C a) * r ∈ θ.range) : r ∈ θ.range := by
  obtain ⟨p, hp⟩ := hr
  change θ p = C (Polynomial.X - Polynomial.C a) * r at hp
  have h0 : mateSpec (ι := κ) a (C (Polynomial.X - Polynomial.C a)) = 0 := by
    simp [mateSpec]
  have hz : mateSpec a p = 0 := by
    apply hinj
    rw [map_zero, mateFiber_natural, hp, map_mul, h0, zero_mul]
  obtain ⟨b, hb⟩ := (mateSpec_zero_iff a p).mp hz
  have hc (d : ℂ[X]) : θ (C d) = C d := θ.commutes d
  rw [hb, map_mul, hc] at hp
  have hn : (C (Polynomial.X - Polynomial.C a) : MateRing κ) ≠ 0 := by
    simpa using Polynomial.X_sub_C_ne_zero a
  exact ⟨b, mul_left_cancel₀ hn hp⟩

theorem mate_cancel_denominator {ι κ : Type*} (θ : MateRing ι →ₐ[ℂ[X]] MateRing κ)
    (hinj : ∀ a : ℂ, Function.Injective (mateFiber θ a))
    (d : ℂ[X]) (hd : d ≠ 0) (r : MateRing κ)
    (hr : C d * r ∈ θ.range) : r ∈ θ.range := by
  classical
  let L (a : ℂ) := Polynomial.X - Polynomial.C a
  have cancel (s : Multiset ℂ) : C (s.map L).prod * r ∈ θ.range → r ∈ θ.range := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, mul_assoc]
      exact fun h => ih (mate_cancel_one θ a (hinj a) _ h)
  have he : Polynomial.C d.leadingCoeff⁻¹ * d = (d.roots.map L).prod := calc
    _ = Polynomial.C d.leadingCoeff⁻¹ *
        (Polynomial.C d.leadingCoeff * (d.roots.map L).prod) :=
      congrArg (Polynomial.C d.leadingCoeff⁻¹ * ·) (IsAlgClosed.splits d).eq_prod_roots
    _ = _ := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hd),
        map_one, one_mul]
  have H := θ.range.mul_mem (θ.range.algebraMap_mem (Polynomial.C d.leadingCoeff⁻¹)) hr
  change C (Polynomial.C d.leadingCoeff⁻¹) * (C d * r) ∈ θ.range at H
  rw [← mul_assoc, ← map_mul, he] at H
  exact cancel d.roots H

noncomputable def mateJac {A : Type*} [CommRing A] (F G : MvPolynomial (Fin 2) A) :
    MvPolynomial (Fin 2) A :=
  pderiv 0 F * pderiv 1 G - pderiv 1 F * pderiv 0 G

theorem mateSpec_pderiv {ι : Type*} (a : ℂ) (i : ι) (p : MateRing ι) :
    mateSpec a (pderiv i p) = pderiv i (mateSpec a p) := by
  classical
  have hX (j : ι) : mateSpec a (pderiv i (X j : MateRing ι)) =
      pderiv i (X j : MvPolynomial ι ℂ) := by
    by_cases h : i = j
    · subst j
      simp [pderiv_X]
    · simp [pderiv_X, h, Ne.symm h]
  induction p using MvPolynomial.induction_on with
  | C d => simp [mateSpec_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, mateSpec_X, hp, hX]

theorem mateSpec_jac (a : ℂ) (F G : MateRing (Fin 2)) :
    mateSpec a (mateJac F G) = mateJac (mateSpec a F) (mateSpec a G) := by
  simp only [mateJac, map_sub, map_mul, mateSpec_pderiv]
```
