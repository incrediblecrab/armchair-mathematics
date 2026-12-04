```lean
open MvPolynomial

noncomputable abbrev russellFiveRelation : MvPolynomial (Fin 5) ℂ :=
  X 1 + X 1 * X 1 * X 0 + X 2 * X 2 + X 3 * X 3 * X 3

set_option maxHeartbeats 1200000 in
/-- Four proposed generators of the Russell cylinder need only pass the five
recovery congruences. The counterexample in their coordinates is `p 1 - 1`. -/
theorem russell_four_generator_witness
    (g : Fin 4 → MvPolynomial (Fin 5) ℂ)
    (p : Fin 5 → MvPolynomial (Fin 4) ℂ)
    (hgen : ∀ i, russellFiveRelation ∣ X i - MvPolynomial.aeval g (p i)) :
    QuotientIsPolynomialRing 4 (p 1 - 1) ∧ ¬ IsCoordinate 4 (p 1 - 1) := by
  classical
  let A := MvPolynomial (Fin 5) ℂ
  let B := MvPolynomial (Fin 4) ℂ
  let D := MvPolynomial (Fin 3) ℂ
  let H : A := russellFiveRelation
  let b : B →ₐ[ℂ] A := MvPolynomial.aeval g
  let l : A →ₐ[ℂ] B := MvPolynomial.aeval p
  have lX (i : Fin 5) : l (X i) = p i := MvPolynomial.aeval_X _ _
  change ∀ i, H ∣ X i - b (p i) at hgen
  have specialize {S : Type} [CommRing S] [Algebra ℂ S]
      (r : A →ₐ[ℂ] S) (hr : r H = 0) (i : Fin 5) : r (b (p i)) = r (X i) := by
    obtain ⟨d, hd⟩ := hgen i
    have h := congrArg r hd
    rw [map_sub, map_mul, hr, zero_mul, sub_eq_zero] at h
    exact h.symm
  let I : Ideal A := Ideal.span {H}
  let π := Ideal.Quotient.mkₐ ℂ I
  let q := π.comp b
  have πH : π H = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton H))
  have hcomp : q.comp l = π := by
    apply MvPolynomial.algHom_ext
    intro i
    change π (b (l (X i))) = π (X i)
    rw [lX]
    exact specialize π πH i

  -- Modulo H, the four variables other than X 0 remain independent.
  let e := MvPolynomial.finSuccEquiv ℂ 4
  let j : B →ₐ[ℂ] A :=
    e.symm.toAlgHom.comp (Polynomial.CAlgHom : B →ₐ[ℂ] Polynomial B)
  have e0 : e (X 0) = Polynomial.X := by apply MvPolynomial.finSuccEquiv_X_zero
  have es (i : Fin 4) : e (X i.succ) = Polynomial.C (X i) := by
    apply MvPolynomial.finSuccEquiv_X_succ
  have e1 : e (X 1) = Polynomial.C (X 0) := es 0
  have e2 : e (X 2) = Polynomial.C (X 1) := es 1
  have e3 : e (X 3) = Polynomial.C (X 2) := es 2
  have form : e H =
      Polynomial.C ((X 0 : B) * X 0) * Polynomial.X +
      Polynomial.C (X 0 + X 1 * X 1 + X 2 * X 2 * X 2 : B) := by
    simp only [H, russellFiveRelation, map_add, map_mul, e0, e1, e2, e3]
    ring
  have hdeg : 0 < (e H).natDegree := by
    by_contra hn
    have h := congrArg (fun f : Polynomial B => f.coeff 1)
      (Polynomial.eq_C_of_natDegree_eq_zero (p := e H) (Nat.eq_zero_of_not_pos hn))
    rw [form] at h
    have hz : (X 0 : B) * X 0 = 0 := by
      simpa [Polynomial.coeff_C_mul] using h
    exact (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) hz
  have hj : Function.Injective (π.comp j) := by
    intro u v huv
    have hm : j u - j v ∈ I := Ideal.Quotient.eq.mp huv
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hm
    have he := congrArg e hd
    change e (e.symm (Polynomial.C u) - e.symm (Polynomial.C v)) = e (H * d) at he
    have hdvd : e H ∣ (Polynomial.C (u - v) : Polynomial B) :=
      ⟨e d, by simpa only [map_sub, map_mul, AlgEquiv.apply_symm_apply] using he⟩
    by_contra hn
    have hle := Polynomial.natDegree_le_of_dvd hdvd
      (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr hn))
    rw [Polynomial.natDegree_C] at hle
    exact (Nat.not_lt_of_ge hle) hdeg

  -- A nonzero kernel element of q would be a fifth independent variable in B.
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
    let x (i : Fin 5) : B := J (X i)
    have hx : (MvPolynomial.aeval x : A →ₐ[ℂ] B) = J := by
      apply MvPolynomial.algHom_ext
      intro i
      exact MvPolynomial.aeval_X x i
    have hi : AlgebraicIndependent ℂ x := by
      change Function.Injective (MvPolynomial.aeval x : A →ₐ[ℂ] B)
      rw [hx]
      exact hE.comp e.injective
    have hle : Cardinal.mk (Fin 5) ≤ Algebra.trdeg ℂ B := hi.cardinalMk_le_trdeg
    have hd : Algebra.trdeg ℂ B = (4 : Cardinal) := by
      simpa only [Cardinal.mk_fin] using
        (IsTranscendenceBasis.mvPolynomial (Fin 4) ℂ).cardinalMk_eq_trdeg.symm
    rw [hd, Cardinal.mk_fin] at hle
    have hbad : (5 : ℕ) ≤ 4 := by exact_mod_cast hle
    omega
  have hlH : l H = 0 :=
    hinj ((DFunLike.congr_fun hcomp H).trans (πH.trans (map_zero q).symm))
  have hlb (u : B) : l (b u) = u :=
    hinj (DFunLike.congr_fun hcomp (b u))
  have rel : p 1 + p 1 * p 1 * p 0 + p 2 * p 2 + p 3 * p 3 * p 3 = 0 := by
    simpa only [H, russellFiveRelation, map_add, map_mul, lX] using hlH

  let F : B := p 1 - 1
  let K : Ideal B := Ideal.span {F}
  let π' := Ideal.Quotient.mkₐ ℂ K
  let v : Fin 5 → D :=
    ![-(1 + X 0 * X 0 + X 1 * X 1 * X 1), 1, X 0, X 1, X 2]
  let σ : A →ₐ[ℂ] D := MvPolynomial.aeval v
  have σX (i : Fin 5) : σ (X i) = v i := MvPolynomial.aeval_X _ _
  have σH : σ H = 0 := by
    simp only [H, russellFiveRelation, map_add, map_mul, σX]
    change 1 + 1 * 1 * (-(1 + (X 0 : D) * X 0 + X 1 * X 1 * X 1)) +
      X 0 * X 0 + X 1 * X 1 * X 1 = 0
    ring
  let Q := σ.comp b
  have Qp (i : Fin 5) : Q (p i) = v i := (specialize σ σH i).trans (σX i)
  have QF : Q F = 0 := by
    change Q (p 1 - 1) = 0
    rw [map_sub, map_one, Qp]
    exact sub_self _
  have kills (u : B) (hu : u ∈ K) : Q u = 0 := by
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hu
    rw [hd, map_mul, QF, zero_mul]
  let L := Ideal.Quotient.liftₐ K Q kills
  have Lπ (u : B) : L (π' u) = Q u :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp K Q kills) u
  let z : D →ₐ[ℂ] B := MvPolynomial.aeval ![p 2, p 3, p 4]
  let β := π'.comp z
  have zX (i : Fin 3) : z (X i) = ![p 2, p 3, p 4] i := MvPolynomial.aeval_X _ _
  have βX (i : Fin 3) : β (X i) = π' (![p 2, p 3, p 4] i) := congrArg π' (zX i)
  have hp1 : π' (p 1) = 1 := by
    have h : π' F = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))
    simpa only [F, map_sub, map_one, sub_eq_zero] using h
  have match' : β.comp σ = π'.comp l := by
    apply MvPolynomial.algHom_ext
    intro i
    change β (σ (X i)) = π' (l (X i))
    rw [σX, lX]
    fin_cases i
    · change β (-(1 + X 0 * X 0 + X 1 * X 1 * X 1)) = π' (p 0)
      simp only [map_neg, map_add, map_one, map_mul, βX]
      change -(1 + π' (p 2) * π' (p 2) + π' (p 3) * π' (p 3) * π' (p 3)) = π' (p 0)
      have h := congrArg π' rel
      simp only [map_add, map_mul, map_zero, hp1, one_mul] at h
      linear_combination -h
    · exact (map_one β).trans hp1.symm
    · exact βX 0
    · exact βX 1
    · exact βX 2
  constructor
  · refine ⟨AlgEquiv.ofAlgHom L β ?_ ?_⟩
    · apply MvPolynomial.algHom_ext
      intro i
      change L (π' (z (X i))) = X i
      rw [Lπ, zX]
      fin_cases i
      · exact Qp 2
      · exact Qp 3
      · exact Qp 4
    · apply AlgHom.ext
      intro u
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ K u
      change β (L (π' t)) = π' t
      rw [Lπ]
      exact (DFunLike.congr_fun match' (b t)).trans (congrArg π' (hlb t))
  · rintro ⟨φ, i, hi⟩
    let o : A →ₐ[ℂ] ℂ := MvPolynomial.aeval (fun _ => 0)
    have oX (i : Fin 5) : o (X i) = 0 := MvPolynomial.aeval_X _ _
    have oH : o H = 0 := by
      simp only [H, russellFiveRelation, map_add, map_mul, oX, zero_mul, zero_add]
    let ε := o.comp b
    have ep (i : Fin 5) : ε (p i) = 0 := (specialize o oH i).trans (oX i)
    let r := ε.toRingHom.comp φ.toAlgHom.toRingHom
    have rs (u : B) : r (φ.symm u) = ε u := by
      change ε (φ (φ.symm u)) = ε u
      rw [AlgEquiv.apply_symm_apply]
    let δ (u : B) := r (pderiv i (φ.symm u))
    have dadd (u v : B) : δ (u + v) = δ u + δ v := by simp only [δ, map_add]
    have dmul (u v : B) : δ (u * v) = ε u * δ v + ε v * δ u := by
      simp only [δ, map_mul φ.symm, Derivation.leibniz, smul_eq_mul, map_add, map_mul, rs]
    have d0 : δ 0 = 0 := by simp [δ]
    have hzero : δ (p 1) = 0 := by
      simpa only [dadd, dmul, ep, map_mul, zero_mul, zero_add, add_zero, d0]
        using congrArg δ rel
    have hz : δ (p 1 - 1) = 0 := by simpa [δ] using hzero
    have hone : δ (p 1 - 1) = 1 := by
      change r (pderiv i (φ.symm (p 1 - 1))) = 1
      rw [← hi, AlgEquiv.symm_apply_apply]
      simp [MvPolynomial.pderiv_X]
    exact one_ne_zero (hone.symm.trans hz)
```
