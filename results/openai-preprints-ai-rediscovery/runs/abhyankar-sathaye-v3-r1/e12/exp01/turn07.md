```lean
open scoped Polynomial
open MvPolynomial

theorem mate_injective_of_nonzero_jac
    (θ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ)
    (hj : pderiv 0 (θ (X 0)) * pderiv 1 (θ (X 1)) -
      pderiv 1 (θ (X 0)) * pderiv 0 (θ (X 1)) ≠ 0) :
    Function.Injective θ := by
  classical
  let R := MvPolynomial (Fin 2) ℂ
  let w (m : Fin 2 →₀ ℕ) := m 0 + m 1
  have inc (m : Fin 2 →₀ ℕ) (i : Fin 2) :
      w (m + Finsupp.single i 1) = w m + 1 := by
    fin_cases i <;> simp [w] <;> omega
  have closed (p : R) (hp : θ p = 0) (i : Fin 2) : θ (pderiv i p) = 0 := by
    have e₀ := Problem.repair_plane_chain (pderiv 0) θ p
    have e₁ := Problem.repair_plane_chain (pderiv 1) θ p
    rw [hp, map_zero] at e₀ e₁
    suffices he : θ (pderiv i p) * (pderiv 0 (θ (X 0)) * pderiv 1 (θ (X 1)) -
        pderiv 1 (θ (X 0)) * pderiv 0 (θ (X 1))) = 0 from
      (mul_eq_zero.mp he).resolve_right hj
    fin_cases i
    · linear_combination -(pderiv 1 (θ (X 1))) * e₀ + (pderiv 0 (θ (X 1))) * e₁
    · linear_combination (pderiv 1 (θ (X 0))) * e₀ - (pderiv 0 (θ (X 0))) * e₁
  have aux (n : ℕ) : ∀ p : R, (∀ m, n ≤ w m → p.coeff m = 0) → θ p = 0 → p = 0 := by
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
        · subst m
          simp
        obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
          by_contra! h
          exact hm (Finsupp.ext fun j => h j)
        have hle : Finsupp.single i 1 ≤ m := by
          intro j
          by_cases h : i = j
          · subst j
            simpa using (show 1 ≤ m i by omega)
          · simp [Ne.symm h]
        let e := m - Finsupp.single i 1
        have he : e + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
        have hcoeff := congrArg (fun q : R => q.coeff e) (hD i)
        change (pderiv i p).coeff e = (0 : R).coeff e at hcoeff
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

noncomputable def matePair {A : Type*} [CommRing A] (F G : MvPolynomial (Fin 2) A) :
    MvPolynomial (Fin 2) A →ₐ[A] MvPolynomial (Fin 2) A :=
  aeval ![F,G]

theorem matePair_zero {A : Type*} [CommRing A] (F G : MvPolynomial (Fin 2) A) :
    matePair F G (X 0) = F := aeval_X _ _

theorem matePair_one {A : Type*} [CommRing A] (F G : MvPolynomial (Fin 2) A) :
    matePair F G (X 1) = G := aeval_X _ _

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

theorem mate_pair_repair {A : Type*} [CommRing A]
    (F G H : MvPolynomial (Fin 2) A) (l : A) (p : A[X])
    (h : G - Polynomial.aeval F p = C l * H) :
    (matePair F G).range ≤ (matePair F H).range ∧
      pderiv 0 F * pderiv 1 G - pderiv 1 F * pderiv 0 G =
        C l * (pderiv 0 F * pderiv 1 H - pderiv 1 F * pderiv 0 H) := by
  let R := MvPolynomial (Fin 2) A
  let N := matePair F H
  have hF : F ∈ N.range := ⟨X 0, matePair_zero _ _⟩
  have hH : H ∈ N.range := ⟨X 1, matePair_one _ _⟩
  have e : N.comp (Polynomial.aeval (X 0 : R)) = Polynomial.aeval F := by
    apply Polynomial.algHom_ext
    change N (Polynomial.aeval (X 0 : R) Polynomial.X) = Polynomial.aeval F Polynomial.X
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
      have hc : matePair F G (C c) = C c := (matePair F G).commutes c
      rw [hc]
      exact N.range.algebraMap_mem c
    | add f g hf hg => rw [map_add]; exact N.range.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul]
      apply N.range.mul_mem hf
      fin_cases i
      · rwa [matePair_zero]
      · rwa [matePair_one]
  · let D : Derivation A R R := pderiv 0 F • pderiv 1 - pderiv 1 F • pderiv 0
    have df : D F = 0 := by
      change pderiv 0 F * pderiv 1 F - pderiv 1 F * pderiv 0 F = 0
      ring
    have dc : D (C l) = 0 := by simp
    change D G = C l * D H
    rw [he, map_add, mate_deriv_aeval_zero D F df, add_zero, Derivation.leibniz, dc]
    simp [smul_eq_mul]

theorem mate_specialize_aeval (a : ℂ) (F : MvPolynomial (Fin 2) ℂ[X]) (p : ℂ[X]) :
    MvPolynomial.map (Polynomial.evalRingHom a)
      (Polynomial.aeval F (p.map (Polynomial.C : ℂ →+* ℂ[X]))) =
    Polynomial.aeval (MvPolynomial.map (Polynomial.evalRingHom a) F) p := by
  let σ := MvPolynomial.map (σ := Fin 2) (Polynomial.evalRingHom a)
  let E : (ℂ[X])[X] →ₐ[ℂ[X]] MvPolynomial (Fin 2) ℂ[X] := Polynomial.aeval F
  let V : ℂ[X] →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := Polynomial.aeval (σ F)
  have ec (r : ℂ[X]) : E (Polynomial.C r) = C r := E.commutes r
  have vc (c : ℂ) : V (Polynomial.C c) = C c := V.commutes c
  have ex : E Polynomial.X = F := Polynomial.aeval_X _
  have vx : V Polynomial.X = σ F := Polynomial.aeval_X _
  have sc (c : ℂ) : σ (C (Polynomial.C c)) = C c := by simp [σ]
  change σ (E (p.map Polynomial.C)) = V p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_mul, map_pow, ec, vc, ex, vx, sc]
```
