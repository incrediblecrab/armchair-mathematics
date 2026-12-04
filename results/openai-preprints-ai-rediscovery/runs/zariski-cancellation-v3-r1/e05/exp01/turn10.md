```lean
namespace SliceSpread

open MvPolynomial

private def shift {A R S : Type} [CommRing A] [Algebra ℂ A]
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
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.apply_symm_apply] using
    DFunLike.congr_fun he (e.symm r)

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
      change F h (F k (X (some i))) = X (some i)
      simpa only [AlgHom.comp_apply, j, rename_X] using DFunLike.congr_fun hc (X i)
  exact ⟨AlgEquiv.ofAlgHom (F T) (F (-T))
    (cancel T (-T) (by rw [map_neg, F0, neg_add_cancel]))
    (cancel (-T) T (by rw [F0, add_neg_cancel])), F0 T, moveX T⟩

end SliceSpread

example {K : Type} [Field K] [Algebra.FiniteType ℤ K] : Finite K := by exact?
example {K : Type} [Field K] [Algebra.FiniteType ℤ K] : Algebra.IsIntegral ℤ K := by exact?
```
