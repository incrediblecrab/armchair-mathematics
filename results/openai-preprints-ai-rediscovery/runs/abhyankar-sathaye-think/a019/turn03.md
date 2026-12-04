```lean
open MvPolynomial
open scoped Polynomial

set_option maxHeartbeats 3200000

private theorem exchange_pull_presentation
    {k R A B : Type*} [CommRing k] [CommRing R] [CommRing A] [CommRing B]
    [Algebra k R] [Algebra k A] [Algebra k B]
    (e : R ≃ₐ[k] A) (g : A) (q : A →ₐ[k] B) (hq : Function.Surjective q)
    (hk : ∀ a : A, q a = 0 ↔ g ∣ a) :
    Nonempty ((R ⧸ Ideal.span {e.symm g}) ≃ₐ[k] B) := by
  let f := q.comp e.toAlgHom
  let I := Ideal.span {e.symm g}
  have ker (r : R) : f r = 0 ↔ r ∈ I := by
    change q (e r) = 0 ↔ r ∈ Ideal.span {e.symm g}
    rw [hk, Ideal.mem_span_singleton]
    constructor
    · intro h
      simpa only [AlgEquiv.symm_apply_apply] using map_dvd e.symm h
    · intro h
      simpa only [AlgEquiv.apply_symm_apply] using map_dvd e h
  let π := Ideal.Quotient.mkₐ k I
  let l := Ideal.Quotient.liftₐ I f (fun r hr => (ker r).mpr hr)
  have hl (r : R) : l (π r) = f r :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I f (fun r hr => (ker r).mpr hr)) r
  refine ⟨AlgEquiv.ofBijective l ⟨?_, ?_⟩⟩
  · intro x y h
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I y
    change l (π r) = l (π s) at h
    rw [hl, hl] at h
    apply Ideal.Quotient.eq.mpr
    exact (ker (r - s)).mp (by rw [map_sub, h, sub_self])
  · intro y
    obtain ⟨a, ha⟩ := hq y
    refine ⟨π (e.symm a), (hl _).trans ?_⟩
    change q (e (e.symm a)) = y
    rwa [AlgEquiv.apply_symm_apply]

private theorem exchange_substitution_derivative {n : ℕ}
    (f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (i : Fin n) (p : MvPolynomial (Fin n) ℂ) :
    pderiv i (f p) = ∑ j, f (pderiv j p) * pderiv i (f (X j)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hc : f (C a) = C a := f.commutes a
    simp [hc]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have hs : (∑ j : Fin n, f (pderiv j (X k)) * pderiv i (f (X j))) =
        pderiv i (f (X k)) := by
      rw [Finset.sum_eq_single k]
      · simp [MvPolynomial.pderiv_X]
      · intro j _ hj
        simp [MvPolynomial.pderiv_X, Ne.symm hj]
      · simp
    rw [map_mul, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hs]

private theorem exchange_stationary_not_coordinate {n : ℕ}
    (F : MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ)
    (hz : ∀ j, eval z (pderiv j F) = 0) : ¬ IsCoordinate n F := by
  rintro ⟨e, i, hi⟩
  let v := (eval z).comp e.toRingEquiv.toRingHom
  have hv (r : MvPolynomial (Fin n) ℂ) : v (e.symm r) = eval z r := by
    change eval z (e (e.symm r)) = eval z r
    rw [AlgEquiv.apply_symm_apply]
  have hb : e.symm F = X i := by rw [← hi, AlgEquiv.symm_apply_apply]
  have h := exchange_substitution_derivative e.symm.toAlgHom i F
  change pderiv i (e.symm F) = ∑ j, e.symm (pderiv j F) * pderiv i (e.symm (X j)) at h
  have hh := congrArg v h
  simp only [hb, map_sum, map_mul, hv, hz, zero_mul, Finset.sum_const_zero] at hh
  simpa [MvPolynomial.pderiv_X] using hh

private theorem exchange_shift_swap_quotient
    {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]
    (p q : B[X]) (σ : B[X] ≃ₐ[k] B[X])
    (hσ : σ Polynomial.X = Polynomial.X - Polynomial.aeval q p) (a : k) :
    Nonempty ((B[X] ⧸ Ideal.span {Polynomial.X -
      Polynomial.aeval (p + Polynomial.C (algebraMap k B a)) q}) ≃ₐ[k] B) := by
  let c := algebraMap k B a
  let v := p + Polynomial.C c
  let ev : B[X] →ₐ[k] B :=
    Polynomial.eval₂AlgHom (AlgHom.id k B) c (fun _ => Commute.all _ _)
  have hs : Function.Surjective ev := by
    intro b
    exact ⟨Polynomial.C b, by simp [ev, Polynomial.eval₂AlgHom_apply]⟩
  have hk (r : B[X]) : ev r = 0 ↔ Polynomial.X - Polynomial.C c ∣ r := by
    change r.IsRoot c ↔ _
    exact Polynomial.dvd_iff_isRoot.symm
  obtain ⟨u⟩ := exchange_pull_presentation σ.symm
    (Polynomial.X - Polynomial.C c) ev hs hk
  change (B[X] ⧸ Ideal.span {σ (Polynomial.X - Polynomial.C c)}) ≃ₐ[k] B at u
  have sc : σ (Polynomial.C c) = Polynomial.C c := σ.commutes a
  have ac : Polynomial.aeval q (Polynomial.C c) = Polynomial.C c :=
    (Polynomial.aeval q).commutes c
  have hshift : σ (Polynomial.X - Polynomial.C c) =
      Polynomial.X - Polynomial.aeval q v := by
    change σ (Polynomial.X - Polynomial.C c) =
      Polynomial.X - Polynomial.aeval q (p + Polynomial.C c)
    rw [map_sub, hσ, sc, map_add, ac]
    abel
  rw [hshift] at u
  obtain ⟨ex⟩ := _root_.Problem.Problem.exchange_fixedPoint_quotients v q
  exact ⟨(ex.symm.restrictScalars k).trans u⟩

private theorem exchange_read_quotient {m : ℕ} (G : (MvPolynomial (Fin m) ℂ)[X])
    (h : Nonempty (((MvPolynomial (Fin m) ℂ)[X] ⧸ Ideal.span {G}) ≃ₐ[ℂ]
      MvPolynomial (Fin m) ℂ)) :
    QuotientIsPolynomialRing (m + 1) ((finSuccEquiv ℂ m).symm G) := by
  let π := Ideal.Quotient.mkₐ ℂ (Ideal.span {G})
  have hπ (r : (MvPolynomial (Fin m) ℂ)[X]) : π r = 0 ↔ G ∣ r :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  obtain ⟨v⟩ := exchange_pull_presentation (finSuccEquiv ℂ m) G π
    (Ideal.Quotient.mkₐ_surjective ℂ _) hπ
  obtain ⟨u⟩ := h
  exact ⟨v.trans u⟩

theorem exchange_straightened_critical_test {m : ℕ}
    (p q : (MvPolynomial (Fin m) ℂ)[X])
    (σ : (MvPolynomial (Fin m) ℂ)[X] ≃ₐ[ℂ] (MvPolynomial (Fin m) ℂ)[X])
    (hσ : σ Polynomial.X = Polynomial.X - Polynomial.aeval q p) :
    let F := (finSuccEquiv ℂ m).symm (Polynomial.X - Polynomial.aeval p q)
    QuotientIsPolynomialRing (m + 1) F ∧
      ((∃ z : Fin (m + 1) → ℂ, ∀ i, eval z (pderiv i F) = 0) → ¬ P) := by
  have h := exchange_shift_swap_quotient p q σ hσ (0 : ℂ)
  simp only [map_zero, add_zero] at h
  have hF := exchange_read_quotient _ h
  refine ⟨hF, ?_⟩
  rintro ⟨z, hz⟩ hP
  exact exchange_stationary_not_coordinate _ z hz (hP (m + 1) (by omega) _ hF)

theorem exchange_square_shift_witness {m : ℕ}
    (p : (MvPolynomial (Fin m) ℂ)[X])
    (σ : (MvPolynomial (Fin m) ℂ)[X] ≃ₐ[ℂ] (MvPolynomial (Fin m) ℂ)[X])
    (hσ : σ Polynomial.X = Polynomial.X - Polynomial.aeval (Polynomial.X ^ 2) p)
    (z : Fin (m + 1) → ℂ)
    (ht : eval z (pderiv 0 ((finSuccEquiv ℂ m).symm p)) ≠ 0)
    (hbase : ∀ i : Fin (m + 1), i ≠ 0 →
      eval z (pderiv i ((finSuccEquiv ℂ m).symm p)) = 0) :
    let r := (finSuccEquiv ℂ m).symm p
    let a := (2 * eval z (pderiv 0 r))⁻¹ - eval z r
    let F := X 0 - (r + C a)^2
    QuotientIsPolynomialRing (m + 1) F ∧ ¬ IsCoordinate (m + 1) F ∧ ¬ P := by
  let B := MvPolynomial (Fin m) ℂ
  let e := finSuccEquiv ℂ m
  let r := e.symm p
  let t := eval z (pderiv 0 r)
  let a := (2 * t)⁻¹ - eval z r
  let c : B := C a
  let v : B[X] := p + Polynomial.C c
  let F := X (0 : Fin (m + 1)) - (r + C a)^2
  change QuotientIsPolynomialRing (m + 1) F ∧ ¬ IsCoordinate (m + 1) F ∧ ¬ P
  have hQ := exchange_shift_swap_quotient p (Polynomial.X ^ 2) σ hσ a
  change Nonempty ((B[X] ⧸ Ideal.span {Polynomial.X -
    Polynomial.aeval v ((Polynomial.X : B[X]) ^ 2)}) ≃ₐ[ℂ] B) at hQ
  rw [map_pow, Polynomial.aeval_X] at hQ
  have heF : e F = Polynomial.X - v^2 := by
    have hC : e (C a) = Polynomial.C c := e.commutes a
    have hX : e (X 0) = Polynomial.X := by apply finSuccEquiv_X_zero
    change e (X 0 - (e.symm p + C a)^2) = _
    rw [map_sub, map_pow, map_add, AlgEquiv.apply_symm_apply, hC, hX]
  have hF : QuotientIsPolynomialRing (m + 1) F := by
    have h := exchange_read_quotient (m := m) (Polynomial.X - v^2) hQ
    change QuotientIsPolynomialRing (m + 1) (e.symm (Polynomial.X - v^2)) at h
    rwa [← heF, AlgEquiv.symm_apply_apply] at h
  have hval : eval z (r + C a) = (2*t)⁻¹ := by
    rw [map_add, eval_C]
    dsimp only [a]
    abel
  have hcrit (i : Fin (m + 1)) : eval z (pderiv i F) = 0 := by
    have hDc : pderiv i (C a : MvPolynomial (Fin (m + 1)) ℂ) = 0 := by simp
    have hd : eval z (pderiv i F) =
        eval z (pderiv i (X 0)) - 2 * eval z (r + C a) * eval z (pderiv i r) := by
      simp only [F, pow_two, map_sub, Derivation.leibniz, smul_eq_mul, map_add,
        map_mul, hDc, add_zero, map_zero] <;> ring
    rw [hd, hval]
    by_cases hi : i = 0
    · subst i
      have hx : eval z (pderiv 0 (X (0 : Fin (m + 1)))) = 1 := by
        simp [MvPolynomial.pderiv_X]
      rw [hx]
      change 1 - 2 * (2*t)⁻¹ * t = 0
      have ht' : t ≠ 0 := ht
      field_simp [ht'] <;> ring
    · have hh : eval z (pderiv i r) = 0 := hbase i hi
      simp [MvPolynomial.pderiv_X, hi, Ne.symm hi, hh]
  have hn := exchange_stationary_not_coordinate F z hcrit
  exact ⟨hF, hn, fun hP => hn (hP (m + 1) (by omega) F hF)⟩
```
