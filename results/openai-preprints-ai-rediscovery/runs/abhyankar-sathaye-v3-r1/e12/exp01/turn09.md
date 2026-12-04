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

theorem mateFiber_X {ι κ : Type*} (θ : MateRing ι →ₐ[ℂ[X]] MateRing κ) (a : ℂ) (i : ι) :
    mateFiber θ a (X i) = mateSpec a (θ (X i)) := aeval_X _ _

theorem mateFiber_natural {ι κ : Type*} (θ : MateRing ι →ₐ[ℂ[X]] MateRing κ)
    (a : ℂ) (p : MateRing ι) :
    mateFiber θ a (mateSpec a p) = mateSpec a (θ p) := by
  have hc (d : ℂ[X]) : θ (C d) = C d := θ.commutes d
  induction p using MvPolynomial.induction_on with
  | C d =>
    simp only [hc, mateSpec_C]
    exact (mateFiber θ a).commutes _
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, mateSpec_X, mateFiber_X]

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

theorem mate_C_ne_zero {A ι : Type*} [CommRing A] {d : A} (hd : d ≠ 0) :
    (C d : MvPolynomial ι A) ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ : ι => (0 : A))) h
  exact hd (by simpa only [MvPolynomial.eval_C, map_zero] using he)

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
  exact ⟨b, mul_left_cancel₀ (mate_C_ne_zero (Polynomial.X_sub_C_ne_zero a)) hp⟩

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

def MateGeneric (θ : MateRing (Fin 2) →ₐ[ℂ[X]] MateRing (Fin 2)) : Prop :=
  ∀ i : Fin 2, ∃ d : ℂ[X], d ≠ 0 ∧ C d * X i ∈ θ.range

theorem mate_aut_of_fiber_injective (θ : MateRing (Fin 2) →ₐ[ℂ[X]] MateRing (Fin 2))
    (hg : MateGeneric θ) (hi : ∀ a : ℂ, Function.Injective (mateFiber θ a)) :
    ∃ e : MateRing (Fin 2) ≃ₐ[ℂ[X]] MateRing (Fin 2), e.toAlgHom = θ := by
  have hx (i : Fin 2) : X i ∈ θ.range := by
    obtain ⟨d, hd, he⟩ := hg i
    exact mate_cancel_denominator θ hi d hd _ he
  have hs : Function.Surjective θ := by
    intro p
    change p ∈ θ.range
    induction p using MvPolynomial.induction_on with
    | C d => exact θ.range.algebraMap_mem d
    | add f g hf hh => exact θ.range.add_mem hf hh
    | mul_X f i hf => exact θ.range.mul_mem hf (hx i)
  exact ⟨AlgEquiv.ofBijective θ ⟨Problem.pencil_hopfian θ.toRingHom hs, hs⟩, rfl⟩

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
    · simp [pderiv_X, Ne.symm h]
  induction p using MvPolynomial.induction_on with
  | C d => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, mateSpec_X, hp, hX]

theorem mateSpec_jac (a : ℂ) (F G : MateRing (Fin 2)) :
    mateSpec a (mateJac F G) = mateJac (mateSpec a F) (mateSpec a G) := by
  simp only [mateJac, map_sub, map_mul, mateSpec_pderiv]

theorem mate_chain {A : Type*} [CommRing A]
    (θ : MvPolynomial (Fin 2) A →ₐ[A] MvPolynomial (Fin 2) A)
    (i : Fin 2) (p : MvPolynomial (Fin 2) A) :
    pderiv i (θ p) =
      θ (pderiv 0 p) * pderiv i (θ (X 0)) + θ (pderiv 1 p) * pderiv i (θ (X 1)) := by
  have hc (a : A) : θ (C a) = C a := θ.commutes a
  induction p using MvPolynomial.induction_on with
  | C a => simp [hc]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    fin_cases j <;> simp [map_mul, Derivation.leibniz, smul_eq_mul, hp, pderiv_X] <;> ring

theorem mate_jac_comp {A : Type*} [CommRing A]
    (θ : MvPolynomial (Fin 2) A →ₐ[A] MvPolynomial (Fin 2) A)
    (p q : MvPolynomial (Fin 2) A) :
    mateJac (θ p) (θ q) = θ (mateJac p q) * mateJac (θ (X 0)) (θ (X 1)) := by
  unfold mateJac
  rw [mate_chain θ 0 p, mate_chain θ 1 q, mate_chain θ 1 p, mate_chain θ 0 q]
  simp only [map_sub, map_mul]
  ring

theorem mate_generic_jac (θ : MateRing (Fin 2) →ₐ[ℂ[X]] MateRing (Fin 2))
    (hg : MateGeneric θ) :
    ∃ d : ℂ[X], d ≠ 0 ∧ mateJac (θ (X 0)) (θ (X 1)) = C d := by
  obtain ⟨b, hb, p, hp⟩ := hg 0
  obtain ⟨c, hc, q, hq⟩ := hg 1
  change θ p = C b * X 0 at hp
  change θ q = C c * X 1 at hq
  have he := mate_jac_comp θ p q
  rw [hp, hq] at he
  have hleft : mateJac (C b * X 0 : MateRing (Fin 2)) (C c * X 1) = C (b * c) := by
    simp [mateJac, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X]
  rw [hleft] at he
  have hn : (C (b * c) : MateRing (Fin 2)) ≠ 0 := mate_C_ne_zero (mul_ne_zero hb hc)
  let J := mateJac (θ (X 0)) (θ (X 1))
  change C (b * c) = θ (mateJac p q) * J at he
  have hJ : J ≠ 0 := fun h => hn (by rw [he, h, mul_zero])
  have hK : θ (mateJac p q) ≠ 0 := fun h => hn (by rw [he, h, zero_mul])
  have hd := congrArg MvPolynomial.totalDegree he
  rw [totalDegree_C, totalDegree_mul_of_isDomain hK hJ] at hd
  have hjc : J = C (J.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  refine ⟨J.coeff 0, ?_, hjc⟩
  intro hz
  exact hJ (hjc.trans (by rw [hz, map_zero]))

theorem mate_line_data {f : MvPolynomial (Fin 2) ℂ}
    (hf : QuotientIsPolynomialRing 2 f) :
    0 < f.totalDegree ∧
    ∃ ρ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ[X],
      Function.Surjective ρ ∧ ∀ r, ρ r = 0 ↔ f ∣ r := by
  refine ⟨Problem.quotientPolynomial_totalDegree_pos (by decide : 1 ≤ 2) hf, ?_⟩
  obtain ⟨e⟩ := hf
  let L := MvPolynomial (Fin 1) ℂ
  let s : L →ₐ[ℂ] ℂ[X] := aeval fun _ => Polynomial.X
  let b : ℂ[X] →ₐ[ℂ] L := Polynomial.aeval (X 0)
  have sx (i : Fin 1) : s (X i) = Polynomial.X := aeval_X _ _
  have bx : b Polynomial.X = X 0 := Polynomial.aeval_X _
  have sb : s.comp b = AlgHom.id ℂ _ := by
    apply Polynomial.algHom_ext
    change s (b Polynomial.X) = Polynomial.X
    rw [bx, sx]
  have bs : b.comp s = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    change b (s (X i)) = X i
    rw [sx, bx, Subsingleton.elim i (0 : Fin 1)]
  let v := e.trans (AlgEquiv.ofAlgHom s b sb bs)
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {f})
  refine ⟨v.toAlgHom.comp q, v.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ _), ?_⟩
  intro r
  change v (Ideal.Quotient.mk _ r) = 0 ↔ _
  rw [← map_zero v, v.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

noncomputable def matePair {A : Type*} [CommRing A] (F G : MvPolynomial (Fin 2) A) :
    MvPolynomial (Fin 2) A →ₐ[A] MvPolynomial (Fin 2) A := aeval ![F,G]

theorem matePair_zero {A : Type*} [CommRing A] (F G : MvPolynomial (Fin 2) A) :
    matePair F G (X 0) = F := aeval_X _ _

theorem matePair_one {A : Type*} [CommRing A] (F G : MvPolynomial (Fin 2) A) :
    matePair F G (X 1) = G := aeval_X _ _

theorem mate_descent_of_steps (F G : MateRing (Fin 2))
    (hg : MateGeneric (matePair F G))
    (lines : ∀ a : ℂ, QuotientIsPolynomialRing 2 (mateSpec a F))
    (kernel : ∀ f g : MvPolynomial (Fin 2) ℂ, 0 < f.totalDegree →
      ∀ ρ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ[X], Function.Surjective ρ →
      (∀ r, ρ r = 0 ↔ f ∣ r) → mateJac f g = 0 → ∃ p : ℂ[X], Polynomial.aeval f p = g)
    (inj : ∀ θ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ,
      mateJac (θ (X 0)) (θ (X 1)) ≠ 0 → Function.Injective θ)
    (repair : ∀ (T : MateRing (Fin 2)) (d : ℂ[X]), d ≠ 0 → mateJac F T = C d →
      ∀ a : ℂ, d.IsRoot a → ∀ p : ℂ[X], Polynomial.aeval (mateSpec a F) p = mateSpec a T →
      ∃ (H : MateRing (Fin 2)) (b : ℂ[X]), (matePair F T).range ≤ (matePair F H).range ∧
        b ≠ 0 ∧ mateJac F H = C b ∧ b.natDegree + 1 = d.natDegree) :
    ∃ e : MateRing (Fin 2) ≃ₐ[ℂ[X]] MateRing (Fin 2), e (X 0) = F := by
  classical
  obtain ⟨d, hd, hJ⟩ := mate_generic_jac _ hg
  rw [matePair_zero, matePair_one] at hJ
  suffices aux : ∀ n : ℕ, ∀ T : MateRing (Fin 2), ∀ b : ℂ[X], b.natDegree = n →
      MateGeneric (matePair F T) → b ≠ 0 → mateJac F T = C b →
      ∃ e : MateRing (Fin 2) ≃ₐ[ℂ[X]] MateRing (Fin 2), e (X 0) = F from
    aux _ G d rfl hg hd hJ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T b hn hgen hb hdet
    by_cases hx : ∃ a : ℂ, b.IsRoot a
    · obtain ⟨a, ha⟩ := hx
      obtain ⟨hpos, ρ, hsur, hker⟩ := mate_line_data (lines a)
      have hz : mateJac (mateSpec a F) (mateSpec a T) = 0 := by
        rw [← mateSpec_jac, hdet, mateSpec_C, show b.eval a = 0 from ha, map_zero]
      obtain ⟨p, hp⟩ := kernel _ _ hpos ρ hsur hker hz
      obtain ⟨H, c, hle, hc, hJc, hdeg⟩ := repair T b hb hdet a ha p hp
      apply ih c.natDegree (by omega) H c rfl _ hc hJc
      intro i
      obtain ⟨v, hv, hi⟩ := hgen i
      exact ⟨v, hv, hle hi⟩
    · have hfaith (a : ℂ) : Function.Injective (mateFiber (matePair F T) a) := by
        apply inj
        rw [mateFiber_X, mateFiber_X, matePair_zero, matePair_one, ← mateSpec_jac, hdet,
          mateSpec_C]
        exact mate_C_ne_zero (fun hz => hx ⟨a, hz⟩)
      obtain ⟨e, he⟩ := mate_aut_of_fiber_injective _ hgen hfaith
      exact ⟨e, (DFunLike.congr_fun he (X 0)).trans (matePair_zero F T)⟩
```
