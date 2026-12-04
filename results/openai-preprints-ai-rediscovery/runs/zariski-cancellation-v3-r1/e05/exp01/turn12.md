```lean
namespace SliceSpread

open MvPolynomial

private noncomputable def shift {A R S : Type} [CommRing A] [Algebra ℂ A]
    [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (e : Polynomial A ≃ₐ[ℂ] R) (j : R →ₐ[ℂ] S) (h : S) :
    R →ₐ[ℂ] S :=
  (Polynomial.eval₂AlgHom ((j.comp e.toAlgHom).comp Polynomial.CAlgHom)
    (j (e Polynomial.X) + h) (fun _ => Commute.all _ _)).comp e.symm.toAlgHom

private theorem cylinder_ext {A R S : Type} [CommRing A] [Algebra ℂ A]
    [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (e : Polynomial A ≃ₐ[ℂ] R) {f g : R →ₐ[ℂ] S}
    (hC : ∀ a, f (e (Polynomial.C a)) = g (e (Polynomial.C a)))
    (hX : f (e Polynomial.X) = g (e Polynomial.X)) : f = g := by
  have he : f.comp e.toAlgHom = g.comp e.toAlgHom := by
    apply Polynomial.algHom_ext'
    · exact AlgHom.ext hC
    · exact hX
  apply AlgHom.ext
  intro r
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using
    DFunLike.congr_fun he (e.symm r)

set_option maxHeartbeats 1600000 in
theorem cylinder_translation_certificate {ι A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial ι ℂ) :
    ∃ E : MvPolynomial (Option ι) ℂ ≃ₐ[ℂ] MvPolynomial (Option ι) ℂ,
      E (X none) = X none ∧
      E (rename some (e Polynomial.X)) = rename some (e Polynomial.X) + X none := by
  let R := MvPolynomial ι ℂ
  let W := MvPolynomial (Option ι) ℂ
  let j : R →ₐ[ℂ] W := rename some
  let T : W := X none
  let F (h : W) : W →ₐ[ℂ] W :=
    aeval fun o : Option ι => o.elim T (fun i => shift e j h (X i))
  have F0 (h : W) : F h T = T := MvPolynomial.aeval_X _ _
  have Fj (h : W) : (F h).comp j = shift e j h := by
    apply MvPolynomial.algHom_ext
    intro i
    change F h (rename some (X i)) = _
    rw [rename_X]
    exact MvPolynomial.aeval_X _ _
  have fixC (h : W) (a : A) :
      F h (j (e (Polynomial.C a))) = j (e (Polynomial.C a)) := by
    change ((F h).comp j) _ = _
    rw [Fj]
    simp [shift, Polynomial.eval₂AlgHom_apply]
  have moveX (h : W) : F h (j (e Polynomial.X)) = j (e Polynomial.X) + h := by
    change ((F h).comp j) _ = _
    rw [Fj]
    simp [shift, Polynomial.eval₂AlgHom_apply]
  have cancel (h k : W) (hh : F h k + h = 0) :
      (F h).comp (F k) = AlgHom.id ℂ W := by
    have hc : ((F h).comp (F k)).comp j = j := by
      apply cylinder_ext e
      · intro a
        change F h (F k (j (e (Polynomial.C a)))) = _
        rw [fixC, fixC]
      · change F h (F k (j (e Polynomial.X))) = _
        rw [moveX, map_add, moveX]
        linear_combination hh
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none =>
      change F h (F k T) = T
      rw [F0, F0]
    | some i =>
      have hi : F h (F k (j (X i))) = j (X i) := DFunLike.congr_fun hc (X i)
      have hj : j (X i) = X (some i) := rename_X some i
      rw [hj] at hi
      exact hi
  exact ⟨AlgEquiv.ofAlgHom (F T) (F (-T))
    (cancel T (-T) (by rw [map_neg, F0, neg_add_cancel]))
    (cancel (-T) T (by rw [F0, add_neg_cancel])), F0 T, moveX T⟩

private noncomputable def pull {ι K : Type} [Field K]
    (F : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) (x : ι → K) (i : ι) : K :=
  aeval x (F (X i))

private theorem pull_eval {ι K : Type} [Field K]
    (F : MvPolynomial ι K →ₐ[K] MvPolynomial ι K) (x : ι → K) (p : MvPolynomial ι K) :
    aeval (pull F x) p = aeval x (F p) := by
  have he : aeval (pull F x) = (aeval x).comp F := by
    apply MvPolynomial.algHom_ext
    intro i
    exact aeval_X _ _
  exact DFunLike.congr_fun he p

theorem uniform_of_translation_certificate {ι K : Type} [Field K] [Fintype K]
    [DecidableEq K] [Fintype ι] [DecidableEq ι]
    (s : MvPolynomial ι K)
    (E : MvPolynomial (Option ι) K ≃ₐ[K] MvPolynomial (Option ι) K)
    (hfix : E (X none) = X none)
    (hmove : E (rename some s) = rename some s + X none) (c : K) :
    (∑ x : ι → K, if aeval x s = c then (1 : ℕ) else 0) =
      ∑ x : ι → K, if aeval x s = 0 then 1 else 0 := by
  classical
  let W := MvPolynomial (Option ι) K
  let ins (x : ι → K) (o : Option ι) : K := o.elim c x
  let L (F : W →ₐ[K] W) (x : ι → K) (i : ι) := pull F (ins x) (some i)
  have extend (F : W →ₐ[K] W) (hF : F (X none) = X none) (x : ι → K) :
      ins (L F x) = pull F (ins x) := by
    funext o
    cases o with
    | none =>
      change c = aeval (ins x) (F (X none))
      rw [hF, aeval_X]
      rfl
    | some i => rfl
  have inv (D : W ≃ₐ[K] W) (hD : D (X none) = X none) (x : ι → K) :
      L D.symm.toAlgHom (L D.toAlgHom x) = x := by
    funext i
    change aeval (ins (L D.toAlgHom x)) (D.symm (X (some i))) = x i
    rw [extend D.toAlgHom hD, pull_eval]
    change aeval (ins x) (D (D.symm (X (some i)))) = x i
    rw [D.apply_symm_apply, aeval_X]
    rfl
  have hfix' : E.symm (X none) = X none := by
    apply E.injective
    rw [E.apply_symm_apply, hfix]
  let b : (ι → K) ≃ (ι → K) :=
    ⟨L E.toAlgHom, L E.symm.toAlgHom, inv E hfix, inv E.symm hfix'⟩
  have ren (x : ι → K) : aeval (ins x) (rename some s) = aeval x s := by
    have he : (aeval (ins x)).comp (rename some) = aeval x := by
      apply MvPolynomial.algHom_ext
      intro i
      change aeval (ins x) (rename some (X i)) = aeval x (X i)
      rw [rename_X, aeval_X, aeval_X]
    exact DFunLike.congr_fun he s
  have move (x : ι → K) : aeval (b x) s = aeval x s + c := by
    calc
      _ = aeval (ins (L E.toAlgHom x)) (rename some s) := (ren _).symm
      _ = aeval x s + c := by
        rw [extend E.toAlgHom hfix, pull_eval]
        change aeval (ins x) (E (rename some s)) = _
        rw [hmove, map_add, ren, aeval_X]
        rfl
  calc
    _ = ∑ x : ι → K, if aeval (b x) s = c then 1 else 0 :=
      (Equiv.sum_comp b (fun x => if aeval x s = c then (1 : ℕ) else 0)).symm
    _ = _ := by simp only [move, add_eq_right]

end SliceSpread

#find (Ideal.under _ _).IsMaximal
#find (Ideal.comap MvPolynomial.C _).IsMaximal
#find IsJacobsonRing _ → _
#check MvPolynomial.isMaximal_comap_C_of_isJacobsonRing
#check MvPolynomial.exists_fin_rename
#check MvPolynomial.mem_range_map_iff_coeffs_subset
#check MvPolynomial.coeffs
#check MvPolynomial.map_injective
#check Algebra.FiniteType.iff_quotient_mvPolynomial''
#check Ideal.Quotient.finite_of_isMaximal
#check Ideal.Quotient.field
#check Int.ideal_span_isPrincipal
#check Int.quotientSpanEquivZMod
#check Module.finite_of_finite
#check Module.finrank
```

