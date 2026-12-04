```lean
open scoped Polynomial
open MvPolynomial

abbrev MateR := MvPolynomial (Fin 2) ℂ[X]
abbrev MateS := MvPolynomial (Fin 2) ℂ

noncomputable abbrev mateSpec (a : ℂ) : MateR →+* MateS :=
  MvPolynomial.map (Polynomial.evalRingHom a)

noncomputable def matePair {A : Type*} [CommRing A] (F G : MvPolynomial (Fin 2) A) :
    MvPolynomial (Fin 2) A →ₐ[A] MvPolynomial (Fin 2) A := aeval ![F,G]

theorem matePair_zero {A : Type*} [CommRing A] (F G : MvPolynomial (Fin 2) A) :
    matePair F G (X 0) = F := aeval_X _ _

theorem matePair_one {A : Type*} [CommRing A] (F G : MvPolynomial (Fin 2) A) :
    matePair F G (X 1) = G := aeval_X _ _

noncomputable def mateJac {A : Type*} [CommRing A] (F G : MvPolynomial (Fin 2) A) :
    MvPolynomial (Fin 2) A :=
  pderiv 0 F * pderiv 1 G - pderiv 1 F * pderiv 0 G

def MateGeneric (F G : MateR) : Prop :=
  ∀ i : Fin 2, ∃ d : ℂ[X], d ≠ 0 ∧ C d * X i ∈ (matePair F G).range

theorem mate_C_ne_zero {A ι : Type*} [CommRing A] {d : A} (hd : d ≠ 0) :
    (C d : MvPolynomial ι A) ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ : ι => (0 : A))) h
  exact hd (by simpa only [MvPolynomial.eval_C, map_zero] using he)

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

theorem mate_generic_jac (F G : MateR) (hg : MateGeneric F G) :
    ∃ d : ℂ[X], d ≠ 0 ∧ mateJac F G = C d := by
  let θ := matePair F G
  obtain ⟨b, hb, p, hp⟩ := hg 0
  obtain ⟨c, hc, q, hq⟩ := hg 1
  change θ p = C b * X 0 at hp
  change θ q = C c * X 1 at hq
  have he := mate_jac_comp θ p q
  rw [hp, hq, show θ (X 0) = F from matePair_zero _ _,
    show θ (X 1) = G from matePair_one _ _] at he
  have hleft : mateJac (C b * X 0 : MateR) (C c * X 1) = C (b * c) := by
    simp [mateJac, Derivation.leibniz, smul_eq_mul, pderiv_X]
  rw [hleft] at he
  have hn : (C (b * c) : MateR) ≠ 0 := mate_C_ne_zero (mul_ne_zero hb hc)
  let J := mateJac F G
  change C (b * c) = θ (mateJac p q) * J at he
  have hJ : J ≠ 0 := fun h => hn (by rw [he, h, mul_zero])
  have hK : θ (mateJac p q) ≠ 0 := fun h => hn (by rw [he, h, zero_mul])
  have hd := congrArg MvPolynomial.totalDegree he
  rw [totalDegree_C, totalDegree_mul_of_isDomain hK hJ] at hd
  have hjc : J = C (J.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  refine ⟨J.coeff 0, ?_, hjc⟩
  intro hz
  exact hJ (hjc.trans (by rw [hz, map_zero]))

theorem mate_line_data {f : MateS} (hf : QuotientIsPolynomialRing 2 f) :
    0 < f.totalDegree ∧
    ∃ ρ : MateS →ₐ[ℂ] ℂ[X], Function.Surjective ρ ∧ ∀ r, ρ r = 0 ↔ f ∣ r := by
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

theorem mate_residue_derivative {R : Type*} [CommRing R] [Algebra ℂ R]
    (F : R) (ρ : R →ₐ[ℂ] ℂ[X]) (hker : ∀ r : R, ρ r = 0 ↔ F ∣ r)
    (D : Derivation ℂ R R) (hDF : ρ (D F) = 0)
    (u : R) (hu : ρ u = Polynomial.X) (v : R) :
    ρ (D v) = (ρ v).derivative * ρ (D u) := by
  let E : ℂ[X] →ₐ[ℂ] R := Polynomial.aeval u
  have eX : E Polynomial.X = u := Polynomial.aeval_X _
  have eC (a : ℂ) : E (Polynomial.C a) = algebraMap ℂ R a := E.commutes a
  have re : ρ.comp E = AlgHom.id ℂ ℂ[X] := by
    apply Polynomial.algHom_ext
    change ρ (E Polynomial.X) = Polynomial.X
    rw [eX, hu]
  have re' (p : ℂ[X]) : ρ (E p) = p := DFunLike.congr_fun re p
  have chain (p : ℂ[X]) : D (E p) = E p.derivative * D u := by
    have powers (n : ℕ) : D (E (Polynomial.X ^ n)) =
        E ((Polynomial.X : ℂ[X]) ^ n).derivative * D u := by
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [pow_succ, Polynomial.derivative_mul, Polynomial.derivative_X,
          map_mul, map_add, map_one, eX, Derivation.leibniz, smul_eq_mul, ih] <;> ring
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq] <;> ring
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        map_mul, eC, Derivation.leibniz, smul_eq_mul, powers]
      simp <;> ring
  obtain ⟨s, hs⟩ := (hker (v - E (ρ v))).mp (by rw [map_sub, re', sub_self])
  have hf : ρ F = 0 := (hker F).mpr dvd_rfl
  have he := congrArg (fun r : R => ρ (D r)) hs
  change ρ (D (v - E (ρ v))) = ρ (D (F * s)) at he
  simpa only [map_sub, chain, Derivation.leibniz, smul_eq_mul, map_mul, map_add,
    re', hf, hDF, mul_zero, zero_mul, add_zero, sub_eq_zero] using he

theorem mate_line_kernel (F G : MateS) (hfq : QuotientIsPolynomialRing 2 F)
    (hj : mateJac F G = 0) : ∃ p : ℂ[X], Polynomial.aeval F p = G := by
  obtain ⟨hdeg, ρ, hsur, hker⟩ := mate_line_data hfq
  obtain ⟨u, hu⟩ := hsur Polynomial.X
  let D : Derivation ℂ MateS MateS := pderiv 0 F • pderiv 1 - pderiv 1 F • pderiv 0
  have dapp (v : MateS) : D v = pderiv 0 F * pderiv 1 v - pderiv 1 F * pderiv 0 v := rfl
  have hDF : D F = 0 := by rw [dapp]; ring
  have der := mate_residue_derivative F ρ hker D (by rw [hDF, map_zero]) u hu
  have hdu : ρ (D u) ≠ 0 := by
    intro hz
    have h (v : MateS) : ρ (D v) = 0 := by rw [der v, hz, mul_zero]
    have h₀ : ρ (pderiv 0 F) = 0 := by simpa [dapp, pderiv_X] using h (X 1)
    have h₁ : ρ (pderiv 1 F) = 0 := by simpa [dapp, pderiv_X] using h (X 0)
    have c₀ := mate_residue_derivative F ρ hker (pderiv 0) h₀ u hu
    have c₁ := mate_residue_derivative F ρ hker (pderiv 1) h₁ u hu
    have hy : 1 = (ρ (X 0)).derivative * ρ (pderiv 0 u) := by simpa [pderiv_X] using c₀ (X 0)
    have ht : 0 = (ρ (X 1)).derivative * ρ (pderiv 0 u) := by simpa [pderiv_X] using c₀ (X 1)
    have hv : 1 = (ρ (X 1)).derivative * ρ (pderiv 1 u) := by simpa [pderiv_X] using c₁ (X 1)
    rcases mul_eq_zero.mp ht.symm with h | h
    · exact one_ne_zero (hv.trans (by rw [h, zero_mul]))
    · exact one_ne_zero (hy.trans (by rw [h, mul_zero]))
  have scalar (r : MateS) (hr : D r = 0) : ∃ c : ℂ, F ∣ r - C c := by
    have he := der r
    rw [hr, map_zero] at he
    have hd : (ρ r).derivative = 0 := (mul_eq_zero.mp he.symm).resolve_right hdu
    have hc : ρ r = Polynomial.C ((ρ r).coeff 0) := by
      apply Polynomial.ext
      intro n
      cases n with
      | zero => simp
      | succ n =>
        have hh := congrArg (fun p : ℂ[X] => p.coeff n) hd
        have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        simpa [Polynomial.coeff_derivative, hn, mul_eq_zero] using hh
    refine ⟨(ρ r).coeff 0, (hker _).mp ?_⟩
    rw [map_sub, show ρ (C ((ρ r).coeff 0)) = Polynomial.C ((ρ r).coeff 0) from
      ρ.commutes _, sub_eq_zero]
    exact hc
  have hf : F ≠ 0 := by intro hz; simp [hz] at hdeg
  suffices aux : ∀ d : ℕ, ∀ r : MateS, r.totalDegree = d → D r = 0 →
      ∃ p : ℂ[X], Polynomial.aeval F p = r from aux _ G rfl hj
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro r hd hr
    obtain ⟨c, s, hs⟩ := scalar r hr
    have ec : Polynomial.aeval F (Polynomial.C c) = C c := (Polynomial.aeval F).commutes c
    by_cases hz : s = 0
    · exact ⟨Polynomial.C c, ec.trans (sub_eq_zero.mp (hs.trans (by simp [hz]))).symm⟩
    have hlt := totalDegree_sub r (C c)
    rw [hs, totalDegree_mul_of_isDomain hf hz, totalDegree_C, Nat.max_zero, hd] at hlt
    have hds := congrArg D hs
    have dc : D (C c) = 0 := by rw [dapp]; simp
    simp only [map_sub, hr, dc, sub_self, Derivation.leibniz, smul_eq_mul, hDF,
      mul_zero, add_zero] at hds
    obtain ⟨p, hp⟩ := ih s.totalDegree (by omega) s rfl
      ((mul_eq_zero.mp hds.symm).resolve_left hf)
    refine ⟨Polynomial.C c + Polynomial.X * p, ?_⟩
    rw [map_add, map_mul, ec, Polynomial.aeval_X, hp, ← hs]
    abel

theorem mate_spec_zero (a : ℂ) (p : MateR) :
    mateSpec a p = 0 ↔ C (Polynomial.X - Polynomial.C a) ∣ p := by
  classical
  constructor
  · intro h
    rw [p.as_sum]
    apply Finset.dvd_sum
    intro m _
    have he := congrArg (fun v : MateS => v.coeff m) h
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

theorem mate_spec_partial (a : ℂ) (i : Fin 2) (p : MateR) :
    mateSpec a (pderiv i p) = pderiv i (mateSpec a p) := by
  classical
  have hX (j : Fin 2) : mateSpec a (pderiv i (X j : MateR)) = pderiv i (X j : MateS) := by
    by_cases h : i = j
    · subst j; simp [pderiv_X]
    · simp [pderiv_X, Ne.symm h]
  have sx (j : Fin 2) : mateSpec a (X j) = X j := by simp [mateSpec]
  induction p using MvPolynomial.induction_on with
  | C d => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, sx, hp, hX]

theorem mate_spec_jac (a : ℂ) (F G : MateR) :
    mateSpec a (mateJac F G) = mateJac (mateSpec a F) (mateSpec a G) := by
  simp only [mateJac, map_sub, map_mul, mate_spec_partial]

theorem mate_specialize_aeval (a : ℂ) (F : MateR) (p : ℂ[X]) :
    mateSpec a (Polynomial.aeval F (p.map (Polynomial.C : ℂ →+* ℂ[X]))) =
    Polynomial.aeval (mateSpec a F) p := by
  let σ := mateSpec a
  let E : (ℂ[X])[X] →ₐ[ℂ[X]] MateR := Polynomial.aeval F
  let V : ℂ[X] →ₐ[ℂ] MateS := Polynomial.aeval (σ F)
  have ec (r : ℂ[X]) : E (Polynomial.C r) = C r := E.commutes r
  have vc (c : ℂ) : V (Polynomial.C c) = C c := V.commutes c
  have ex : E Polynomial.X = F := Polynomial.aeval_X _
  have vx : V Polynomial.X = σ F := Polynomial.aeval_X _
  have sc (c : ℂ) : σ (C (Polynomial.C c)) = C c := by simp [σ, mateSpec]
  change σ (E (p.map Polynomial.C)) = V p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_mul, map_pow, ec, vc, ex, vx, sc]

theorem mate_deriv_aeval_zero {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (D : Derivation A R R) (F : R) (hF : D F = 0) (p : A[X]) :
    D (Polynomial.aeval F p) = 0 := by
  let E : A[X] →ₐ[A] R := Polynomial.aeval F
  have ec (c : A) : E (Polynomial.C c) = algebraMap A R c := E.commutes c
  have ex : E Polynomial.X = F := Polynomial.aeval_X _
  have powz (n : ℕ) : D (F ^ n) = 0 := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, Derivation.leibniz, ih, hF]
  change D (E p) = 0
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, ex, ec]
    simp [Derivation.leibniz, powz]

theorem mate_pair_repair (F G H : MateR) (l : ℂ[X]) (p : (ℂ[X])[X])
    (h : G - Polynomial.aeval F p = C l * H) :
    (matePair F G).range ≤ (matePair F H).range ∧ mateJac F G = C l * mateJac F H := by
  let N := matePair F H
  have hF : F ∈ N.range := ⟨X 0, matePair_zero _ _⟩
  have hH : H ∈ N.range := ⟨X 1, matePair_one _ _⟩
  have e : N.comp (Polynomial.aeval (X 0 : MateR)) = Polynomial.aeval F := by
    apply Polynomial.algHom_ext
    change N (Polynomial.aeval (X 0 : MateR) Polynomial.X) = Polynomial.aeval F Polynomial.X
    rw [Polynomial.aeval_X, Polynomial.aeval_X]
    exact matePair_zero _ _
  have hp : Polynomial.aeval F p ∈ N.range := ⟨_, DFunLike.congr_fun e p⟩
  have he : G = C l * H + Polynomial.aeval F p := sub_eq_iff_eq_add.mp h
  have hG : G ∈ N.range := he ▸ N.range.add_mem (N.range.mul_mem (N.range.algebraMap_mem l) hH) hp
  constructor
  · rintro _ ⟨t, rfl⟩
    change matePair F G t ∈ N.range
    induction t using MvPolynomial.induction_on with
    | C c =>
      rw [show matePair F G (C c) = C c from (matePair F G).commutes c]
      exact N.range.algebraMap_mem c
    | add f g hf hg => rw [map_add]; exact N.range.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul]
      apply N.range.mul_mem hf
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
      rcases hi with h | h <;> subst i
      · rwa [matePair_zero]
      · rwa [matePair_one]
  · let D : Derivation ℂ[X] MateR MateR := pderiv 0 F • pderiv 1 - pderiv 1 F • pderiv 0
    have df : D F = 0 := by
      change pderiv 0 F * pderiv 1 F - pderiv 1 F * pderiv 0 F = 0
      ring
    have dc : D (C l) = 0 := by
      change pderiv 0 F * pderiv 1 (C l) - pderiv 1 F * pderiv 0 (C l) = 0
      simp
    change D G = C l * D H
    rw [he, map_add, mate_deriv_aeval_zero D F df, add_zero, Derivation.leibniz, dc]
    simp [smul_eq_mul]

theorem mate_repair_at_root (F G : MateR) (d : ℂ[X]) (hd : d ≠ 0)
    (hJ : mateJac F G = C d) (a : ℂ) (ha : d.IsRoot a)
    (line : QuotientIsPolynomialRing 2 (mateSpec a F)) :
    ∃ (H : MateR) (b : ℂ[X]), (matePair F G).range ≤ (matePair F H).range ∧
      b ≠ 0 ∧ mateJac F H = C b ∧ d = (Polynomial.X - Polynomial.C a) * b ∧
      b.natDegree + 1 = d.natDegree := by
  have hj : mateJac (mateSpec a F) (mateSpec a G) = 0 := by
    rw [← mate_spec_jac, hJ]
    simpa [mateSpec] using congrArg (C (σ := Fin 2)) (show d.eval a = 0 from ha)
  obtain ⟨p, hp⟩ := mate_line_kernel _ _ line hj
  let P := p.map (Polynomial.C : ℂ →+* ℂ[X])
  have hz : mateSpec a (G - Polynomial.aeval F P) = 0 := by
    rw [map_sub, mate_specialize_aeval, hp, sub_self]
  obtain ⟨H, hH⟩ := (mate_spec_zero a _).mp hz
  obtain ⟨hle, hfac⟩ := mate_pair_repair F G H _ P hH
  obtain ⟨b, hb⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hn : b ≠ 0 := fun h => hd (by rw [hb, h, mul_zero])
  refine ⟨H, b, hle, hn, ?_, hb, ?_⟩
  · apply mul_left_cancel₀ (mate_C_ne_zero (ι := Fin 2) (Polynomial.X_sub_C_ne_zero a))
    calc
      _ = mateJac F G := hfac.symm
      _ = C d := hJ
      _ = _ := by rw [hb, map_mul]
  · rw [hb, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hn,
        Polynomial.natDegree_X_sub_C]
    omega

theorem mate_injective_of_nonzero_jac (θ : MateS →ₐ[ℂ] MateS)
    (hj : mateJac (θ (X 0)) (θ (X 1)) ≠ 0) : Function.Injective θ := by
  classical
  let w (m : Fin 2 →₀ ℕ) := m 0 + m 1
  have inc (m : Fin 2 →₀ ℕ) (i : Fin 2) :
      w (m + Finsupp.single i 1) = w m + 1 := by
    fin_cases i <;> simp [w] <;> omega
  have closed (p : MateS) (hp : θ p = 0) (i : Fin 2) : θ (pderiv i p) = 0 := by
    have e₀ := mate_chain θ 0 p
    have e₁ := mate_chain θ 1 p
    rw [hp, map_zero] at e₀ e₁
    suffices he : θ (pderiv i p) * (pderiv 0 (θ (X 0)) * pderiv 1 (θ (X 1)) -
        pderiv 1 (θ (X 0)) * pderiv 0 (θ (X 1))) = 0 from
      (mul_eq_zero.mp he).resolve_right hj
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hi with h | h <;> subst i
    · linear_combination -(pderiv 1 (θ (X 1))) * e₀ + (pderiv 0 (θ (X 1))) * e₁
    · linear_combination (pderiv 1 (θ (X 0))) * e₀ - (pderiv 0 (θ (X 0))) * e₁
  have aux (n : ℕ) : ∀ p : MateS, (∀ m, n ≤ w m → p.coeff m = 0) → θ p = 0 → p = 0 := by
    induction n with
    | zero =>
      intro p H _
      apply MvPolynomial.ext
      intro m
      simpa using H m (Nat.zero_le _)
    | succ n ih =>
      intro p H hp
      have hD (i : Fin 2) : pderiv i p = 0 := by
        apply ih _ ?_ (closed p hp i)
        intro m hm
        have h := H (m + Finsupp.single i 1) (by rw [inc]; omega)
        simp [MvPolynomial.coeff_pderiv, h]
      have hC : p = C (p.coeff 0) := by
        apply MvPolynomial.ext
        intro m
        by_cases hm : m = 0
        · subst m; simp
        obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
          by_contra! h
          exact hm (Finsupp.ext fun j => h j)
        have hle : Finsupp.single i 1 ≤ m := by
          intro j
          by_cases h : i = j
          · subst j; simpa using (show 1 ≤ m i by omega)
          · simp [Ne.symm h]
        let e := m - Finsupp.single i 1
        have he : e + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
        have hcoeff := congrArg (fun q : MateS => q.coeff e) (hD i)
        change (pderiv i p).coeff e = (0 : MateS).coeff e at hcoeff
        have hz : p.coeff m * ((e i : ℂ) + 1) = 0 := by
          simpa [MvPolynomial.coeff_pderiv, he] using hcoeff
        have hne : (e i : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (e i)
        simpa [MvPolynomial.coeff_C, hm, Ne.symm hm] using (mul_eq_zero.mp hz).resolve_right hne
      have hc : θ (C (p.coeff 0)) = C (p.coeff 0) := θ.commutes _
      exact hC.trans (hc.symm.trans ((congrArg θ hC.symm).trans hp))
  apply (injective_iff_map_eq_zero θ).2
  intro p hp
  apply aux (p.support.sup w + 1) p ?_ hp
  intro m hm
  by_contra hn
  have hmem : m ∈ p.support := by simpa using hn
  have hle : w m ≤ p.support.sup w := Finset.le_sup hmem
  omega

theorem mate_cancel_one (θ : MateR →ₐ[ℂ[X]] MateR) (a : ℂ)
    (hj : mateJac (mateSpec a (θ (X 0))) (mateSpec a (θ (X 1))) ≠ 0)
    (r : MateR) (hr : C (Polynomial.X - Polynomial.C a) * r ∈ θ.range) : r ∈ θ.range := by
  let U : MateS →ₐ[ℂ] MateS := aeval (fun i => mateSpec a (θ (X i)))
  have ux (i : Fin 2) : U (X i) = mateSpec a (θ (X i)) := aeval_X _ _
  have hi : Function.Injective U := mate_injective_of_nonzero_jac U (by rwa [ux, ux])
  have mc (c : ℂ[X]) : mateSpec a (C c) = C (c.eval a) := by simp [mateSpec]
  have mx (i : Fin 2) : mateSpec a (X i) = X i := by simp [mateSpec]
  have uc (c : ℂ) : U (C c) = C c := U.commutes c
  have tc (c : ℂ[X]) : θ (C c) = C c := θ.commutes c
  have natl (f : MateR) : U (mateSpec a f) = mateSpec a (θ f) := by
    induction f using MvPolynomial.induction_on with
    | C c => rw [tc, mc, uc]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf => simp only [map_mul, hf, mx, ux]
  obtain ⟨p, hp⟩ := hr
  change θ p = C (Polynomial.X - Polynomial.C a) * r at hp
  have hz : mateSpec a p = 0 := by
    apply hi
    rw [map_zero, natl, hp, map_mul, mc]
    simp
  obtain ⟨b, hb⟩ := (mate_spec_zero a p).mp hz
  rw [hb, map_mul, tc] at hp
  exact ⟨b, mul_left_cancel₀ (mate_C_ne_zero (Polynomial.X_sub_C_ne_zero a)) hp⟩

theorem mate_rootless_aut (F G : MateR) (hg : MateGeneric F G) (d : ℂ[X])
    (hJ : mateJac F G = C d) (hno : ∀ a : ℂ, ¬ d.IsRoot a) :
    ∃ e : MateR ≃ₐ[ℂ[X]] MateR, e (X 0) = F := by
  classical
  let θ := matePair F G
  have one (a : ℂ) (r : MateR) :
      C (Polynomial.X - Polynomial.C a) * r ∈ θ.range → r ∈ θ.range := by
    apply mate_cancel_one
    change mateJac (mateSpec a (matePair F G (X 0))) (mateSpec a (matePair F G (X 1))) ≠ 0
    rw [matePair_zero, matePair_one, ← mate_spec_jac, hJ]
    change MvPolynomial.map (Polynomial.evalRingHom a) (C d) ≠ 0
    rw [MvPolynomial.map_C]
    exact mate_C_ne_zero (hno a)
  have hx (i : Fin 2) : X i ∈ θ.range := by
    obtain ⟨v, hv, hr⟩ := hg i
    change C v * X i ∈ θ.range at hr
    let L (a : ℂ) := Polynomial.X - Polynomial.C a
    have cancel (s : Multiset ℂ) : C (s.map L).prod * X i ∈ θ.range → X i ∈ θ.range := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul, mul_assoc]
        exact fun h => ih (one a _ h)
    have he : Polynomial.C v.leadingCoeff⁻¹ * v = (v.roots.map L).prod := calc
      _ = Polynomial.C v.leadingCoeff⁻¹ *
          (Polynomial.C v.leadingCoeff * (v.roots.map L).prod) :=
        congrArg (Polynomial.C v.leadingCoeff⁻¹ * ·) (IsAlgClosed.splits v).eq_prod_roots
      _ = _ := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hv),
          map_one, one_mul]
    have H := θ.range.mul_mem (θ.range.algebraMap_mem (Polynomial.C v.leadingCoeff⁻¹)) hr
    change C (Polynomial.C v.leadingCoeff⁻¹) * (C v * X i) ∈ θ.range at H
    rw [← mul_assoc, ← map_mul, he] at H
    exact cancel v.roots H
  have hs : Function.Surjective θ := by
    intro p
    change p ∈ θ.range
    induction p using MvPolynomial.induction_on with
    | C c => exact θ.range.algebraMap_mem c
    | add f g hf hh => exact θ.range.add_mem hf hh
    | mul_X f i hf => exact θ.range.mul_mem hf (hx i)
  exact ⟨AlgEquiv.ofBijective θ ⟨Problem.pencil_hopfian θ.toRingHom hs, hs⟩, matePair_zero F G⟩

theorem mate_descent_finite (F G : MateR) (hg : MateGeneric F G) (d : ℂ[X]) (hd : d ≠ 0)
    (hJ : mateJac F G = C d)
    (lines : ∀ a : ℂ, d.IsRoot a → QuotientIsPolynomialRing 2 (mateSpec a F)) :
    ∃ e : MateR ≃ₐ[ℂ[X]] MateR, e (X 0) = F := by
  classical
  suffices aux : ∀ n : ℕ, ∀ T : MateR, ∀ b : ℂ[X], b.natDegree = n →
      MateGeneric F T → b ≠ 0 → mateJac F T = C b → b ∣ d →
      ∃ e : MateR ≃ₐ[ℂ[X]] MateR, e (X 0) = F from aux _ G d rfl hg hd hJ dvd_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T b hn hgen hb hdet hdiv
    by_cases hx : ∃ a : ℂ, b.IsRoot a
    · obtain ⟨a, ha⟩ := hx
      have hda : d.IsRoot a := by
        apply Polynomial.dvd_iff_isRoot.mp
        exact (Polynomial.dvd_iff_isRoot.mpr ha).trans hdiv
      obtain ⟨H, c, hle, hc, he, hfac, hdeg⟩ :=
        mate_repair_at_root F T b hb hdet a ha (lines a hda)
      have hdvd : c ∣ b := hfac ▸ dvd_mul_left _ _
      apply ih c.natDegree (by omega) H c rfl _ hc he (hdvd.trans hdiv)
      intro i
      obtain ⟨v, hv, hi⟩ := hgen i
      exact ⟨v, hv, hle hi⟩
    · exact mate_rootless_aut F T hgen b hdet (fun a ha => hx ⟨a, ha⟩)

theorem mate_descent (F G : MateR) (hg : MateGeneric F G)
    (lines : ∀ a : ℂ, QuotientIsPolynomialRing 2 (mateSpec a F)) :
    ∃ e : MateR ≃ₐ[ℂ[X]] MateR, e (X 0) = F := by
  obtain ⟨d, hd, hJ⟩ := mate_generic_jac F G hg
  exact mate_descent_finite F G hg d hd hJ (fun a _ => lines a)
```
