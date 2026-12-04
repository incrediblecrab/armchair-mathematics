```lean
open MvPolynomial

set_option maxHeartbeats 800000 in
/-- A one-sided certificate for a counterexample. The `p` need only recover the
ambient generators modulo `F`; no inverse identities on the `g` are required.
The last identity certifies a critical point, possibly on a different fiber. -/
theorem notP_of_one_sided_critical_fiber {m k : ℕ}
    (F : MvPolynomial (Fin (m + 1)) ℂ)
    (g : Fin m → MvPolynomial (Fin (m + 1)) ℂ)
    (p : Fin (m + 1) → MvPolynomial (Fin m) ℂ)
    (hgen : ∀ i, F ∣ X i - MvPolynomial.aeval g (p i))
    (hdeg : 0 < ((MvPolynomial.finSuccEquiv ℂ m) F).natDegree)
    (a : Fin (m + 1) → ℂ) (c : ℂ)
    (U V : Fin k → MvPolynomial (Fin (m + 1)) ℂ)
    (hU : ∀ j, eval a (U j) = 0) (hV : ∀ j, eval a (V j) = 0)
    (hcrit : F = C c + ∑ j, U j * V j) : ¬ P := by
  classical
  let A := MvPolynomial (Fin (m + 1)) ℂ
  let B := MvPolynomial (Fin m) ℂ
  let I : Ideal A := Ideal.span {F}
  let π := Ideal.Quotient.mkₐ ℂ I
  let b : B →ₐ[ℂ] A := MvPolynomial.aeval g
  let l : A →ₐ[ℂ] B := MvPolynomial.aeval p
  let q := π.comp b
  have hcomp : q.comp l = π := by
    apply MvPolynomial.algHom_ext
    intro i
    change q (l (X i)) = π (X i)
    rw [show l (X i) = p i from MvPolynomial.aeval_X _ _]
    have he : π (X i) = π (b (p i)) :=
      Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hgen i))
    exact he.symm
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨t, ht⟩ := Ideal.Quotient.mkₐ_surjective ℂ I y
    exact ⟨l t, (DFunLike.congr_fun hcomp t).trans ht⟩

  let e := MvPolynomial.finSuccEquiv ℂ m
  let j : B →ₐ[ℂ] A :=
    e.symm.toAlgHom.comp (Polynomial.CAlgHom : B →ₐ[ℂ] Polynomial B)
  have hj : Function.Injective (π.comp j) := by
    intro u v huv
    have hm : j u - j v ∈ I := Ideal.Quotient.eq.mp huv
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hm
    have he := congrArg e hd
    change e (e.symm (Polynomial.C u) - e.symm (Polynomial.C v)) = e (F * d) at he
    have hdvd : e F ∣ (Polynomial.C (u - v) : Polynomial B) :=
      ⟨e d, by simpa only [map_sub, map_mul, AlgEquiv.apply_symm_apply] using he⟩
    by_contra hn
    have hn' : (Polynomial.C (u - v) : Polynomial B) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hn)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hn'
    rw [Polynomial.natDegree_C] at hle
    exact (Nat.not_lt_of_ge hle) hdeg

  -- A nonzero kernel element would supply one more independent variable
  -- alongside lifts of the independent coefficient ring `j(B)`.
  let s := l.comp j
  have hqs (u : B) : q (s u) = π (j u) := DFunLike.congr_fun hcomp (j u)
  have hinj : Function.Injective q := by
    apply (injective_iff_map_eq_zero q).2
    intro t ht
    by_contra ht'
    let E := Polynomial.eval₂AlgHom s t (fun _ => Commute.all _ _)
    have eC (u : B) : E (Polynomial.C u) = s u := by
      simp [E, Polynomial.eval₂AlgHom_apply]
    have eX : E Polynomial.X = t := by simp [E, Polynomial.eval₂AlgHom_apply]
    have red (w : Polynomial B) : q (E w) = π (j (w.coeff 0)) := calc
      q (E w) = q (E (Polynomial.X * w.divX + Polynomial.C (w.coeff 0))) :=
        congrArg (fun z => q (E z)) (Polynomial.X_mul_divX_add w).symm
      _ = _ := by simp only [map_add, map_mul, eX, eC, ht, hqs, zero_mul, zero_add]
    have hE : Function.Injective E := by
      apply (injective_iff_map_eq_zero E).2
      intro w
      refine Polynomial.recOnHorner (M := fun z => E z = 0 → z = 0) w
        (fun _ => rfl) ?_ ?_
      · intro w u hw hu _ hz
        have h := red (w + Polynomial.C u)
        rw [hz, map_zero] at h
        have hk : (π.comp j) ((w + Polynomial.C u).coeff 0) = (π.comp j) 0 :=
          h.symm.trans (map_zero (π.comp j)).symm
        exact (hu (by simpa [hw] using hj hk)).elim
      · intro w _ ih hz
        rw [map_mul, eX] at hz
        rw [ih ((mul_eq_zero.mp hz).resolve_right ht'), zero_mul]
    let J := E.comp e.toAlgHom
    have hJ : Function.Injective J := hE.comp e.injective
    let x (i : Fin (m + 1)) : B := J (X i)
    have hx : (MvPolynomial.aeval x : A →ₐ[ℂ] B) = J := by
      apply MvPolynomial.algHom_ext
      intro i
      exact MvPolynomial.aeval_X x i
    have hi : AlgebraicIndependent ℂ x := by
      change Function.Injective (MvPolynomial.aeval x : A →ₐ[ℂ] B)
      rwa [hx]
    have hle : Cardinal.mk (Fin (m + 1)) ≤ Algebra.trdeg ℂ B := by
      first
      | exact hi.cardinalMk_le_trdeg
      | simpa using hi.cardinalMk_le_trdeg
      | exact?
    have hd : Algebra.trdeg ℂ B = (m : Cardinal) := by
      simpa only [Cardinal.mk_fin] using
        (IsTranscendenceBasis.mvPolynomial (Fin m) ℂ).cardinalMk_eq_trdeg.symm
    rw [hd, Cardinal.mk_fin] at hle
    have : m + 1 ≤ m := by exact_mod_cast hle
    omega

  intro hP
  have hquot : QuotientIsPolynomialRing (m + 1) F :=
    ⟨(AlgEquiv.ofBijective q ⟨hinj, hq⟩).symm⟩
  obtain ⟨φ, i, hi⟩ := hP (m + 1) (by omega) F hquot
  let v : A →+* ℂ := (eval a).comp φ.toAlgHom.toRingHom
  have vs (u : A) : v (φ.symm u) = eval a u := by
    change eval a (φ (φ.symm u)) = _
    rw [AlgEquiv.apply_symm_apply]
  have hx : φ.symm F = X i := by rw [← hi, AlgEquiv.symm_apply_apply]
  have hc : φ.symm (C c) = C c := φ.symm.commutes c
  have term (t : Fin k) : v (pderiv i (φ.symm (U t * V t))) = 0 := by
    rw [map_mul φ.symm, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, vs, hU, hV, zero_mul, mul_zero, zero_add]
  have hz : v (pderiv i (φ.symm F)) = 0 := by
    rw [hcrit]
    simp only [map_add, map_sum, hc, MvPolynomial.pderiv_C, map_zero, term,
      Finset.sum_const_zero, zero_add]
  exact one_ne_zero (show (1 : ℂ) = 0 by simpa [hx, MvPolynomial.pderiv_X] using hz)
```
