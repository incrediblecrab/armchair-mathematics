```lean
open MvPolynomial
open scoped Polynomial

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

theorem exchange_straightened_critical_test {m : ℕ}
    (p q : (MvPolynomial (Fin m) ℂ)[X])
    (σ : (MvPolynomial (Fin m) ℂ)[X] ≃ₐ[ℂ] (MvPolynomial (Fin m) ℂ)[X])
    (hσ : σ Polynomial.X = Polynomial.X - Polynomial.aeval q p) :
    let F := (finSuccEquiv ℂ m).symm (Polynomial.X - Polynomial.aeval p q)
    QuotientIsPolynomialRing (m + 1) F ∧
      ((∃ z : Fin (m + 1) → ℂ, ∀ i, eval z (pderiv i F) = 0) → ¬ P) := by
  let B := MvPolynomial (Fin m) ℂ
  let G : B[X] := Polynomial.X - Polynomial.aeval p q
  let F := (finSuccEquiv ℂ m).symm G
  let ev : B[X] →ₐ[ℂ] B :=
    Polynomial.eval₂AlgHom (AlgHom.id ℂ B) (0 : B) (fun _ => Commute.all _ _)
  have hs : Function.Surjective ev := by
    intro b
    exact ⟨Polynomial.C b, by simp [ev, Polynomial.eval₂AlgHom_apply]⟩
  have hk (r : B[X]) : ev r = 0 ↔ Polynomial.X ∣ r := by
    have h : Polynomial.X - Polynomial.C (0 : B) ∣ r ↔ r.IsRoot 0 :=
      Polynomial.dvd_iff_isRoot
    change r.IsRoot 0 ↔ Polynomial.X ∣ r
    simpa only [map_zero, sub_zero] using h.symm
  obtain ⟨u⟩ := exchange_pull_presentation σ.symm Polynomial.X ev hs hk
  change (B[X] ⧸ Ideal.span {σ Polynomial.X}) ≃ₐ[ℂ] B at u
  rw [hσ] at u
  obtain ⟨ex⟩ := _root_.Problem.Problem.exchange_fixedPoint_quotients p q
  let π := Ideal.Quotient.mkₐ ℂ (Ideal.span {G})
  have hπ (r : B[X]) : π r = 0 ↔ G ∣ r :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  obtain ⟨v⟩ := exchange_pull_presentation (finSuccEquiv ℂ m) G π
    (Ideal.Quotient.mkₐ_surjective ℂ _) hπ
  have hF : QuotientIsPolynomialRing (m + 1) F :=
    ⟨(v.trans (ex.symm.restrictScalars ℂ)).trans u⟩
  refine ⟨hF, ?_⟩
  rintro ⟨z, hz⟩ hP
  exact exchange_stationary_not_coordinate F z hz (hP (m + 1) (by omega) F hF)
```
