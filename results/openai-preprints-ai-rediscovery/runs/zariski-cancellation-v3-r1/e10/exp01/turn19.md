```lean
namespace SplitConstant

open MvPolynomial
noncomputable section

private def evalAt (A : Type) [CommRing A] [Algebra ℂ A] (c : ℂ) :
    Polynomial A →ₐ[ℂ] A :=
  Polynomial.eval₂AlgHom (AlgHom.id ℂ A) (algebraMap ℂ A c) (fun _ => Commute.all _ _)

private def setLevel (A : Type) [CommRing A] [Algebra ℂ A] (c : ℂ) :
    Polynomial A →ₐ[ℂ] Polynomial A :=
  Polynomial.CAlgHom.comp (evalAt A c)

private theorem setLevel_C {A : Type} [CommRing A] [Algebra ℂ A] (c : ℂ) (a : A) :
    setLevel A c (Polynomial.C a) = Polynomial.C a := by
  change Polynomial.C (evalAt A c (Polynomial.C a)) = Polynomial.C a
  simp [evalAt, Polynomial.eval₂AlgHom_apply]

private theorem setLevel_X {A : Type} [CommRing A] [Algebra ℂ A] (c : ℂ) :
    setLevel A c Polynomial.X = algebraMap ℂ (Polynomial A) c := by
  change Polynomial.C (evalAt A c Polynomial.X) = _
  simp [evalAt, Polynomial.eval₂AlgHom_apply, Polynomial.algebraMap_apply]

private theorem setLevel_fixed {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (F : Polynomial A →ₐ[ℂ] B) (c : ℂ)
    (h : F Polynomial.X = algebraMap ℂ B c) : F.comp (setLevel A c) = F := by
  apply Polynomial.algHom_ext'
  · apply AlgHom.ext
    intro a
    change F (setLevel A c (Polynomial.C a)) = F (Polynomial.C a)
    rw [setLevel_C]
  · change F (setLevel A c Polynomial.X) = F Polynomial.X
    rw [setLevel_X, F.commutes, h]

theorem retract_level_of_split_inclusion {A R S : Type}
    [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (e : Polynomial A ≃ₐ[ℂ] S) (i : R →ₐ[ℂ] S) (q : S →ₐ[ℂ] R)
    (hi : ∀ p, q (i p) = p) (b t : ℂ) (g : R)
    (hs : e Polynomial.X = algebraMap ℂ S b + i g) :
    ∃ ρ : R →ₐ[ℂ] R, ρ g = algebraMap ℂ R t ∧
      ∀ (B : Type) [CommRing B] [Algebra ℂ B] (φ : R →ₐ[ℂ] B),
        φ g = algebraMap ℂ B t → φ.comp ρ = φ := by
  let F := q.comp e.toAlgHom
  let j := e.symm.toAlgHom.comp i
  let K := setLevel A (b+t)
  have hj : j g = Polynomial.X - algebraMap ℂ (Polynomial A) b := by
    change e.symm (i g) = _
    apply e.injective
    rw [e.apply_symm_apply, map_sub, e.commutes, hs] <;> abel
  have hK : K Polynomial.X = algebraMap ℂ (Polynomial A) (b+t) := setLevel_X _
  refine ⟨(F.comp K).comp j, ?_, ?_⟩
  · change F (K (j g)) = _
    simp only [hj, map_sub, hK, K.commutes, F.commutes, map_add] <;> abel
  · intro B _ _ φ hφ
    let Φ := φ.comp F
    have hΦ : Φ Polynomial.X = algebraMap ℂ B (b+t) := by
      change φ (q (e Polynomial.X)) = _
      simp only [hs, map_add, q.commutes, hi, φ.commutes, hφ]
    have hfix : Φ.comp K = Φ := setLevel_fixed Φ (b+t) hΦ
    apply AlgHom.ext
    intro p
    change Φ (K (j p)) = φ p
    calc
      _ = Φ (j p) := DFunLike.congr_fun hfix _
      _ = φ p := by
        change φ (q (e (e.symm (i p)))) = _
        rw [e.apply_symm_apply, hi]

-- If one summand is constant, each fiber of the other is an algebraic
-- retract of its own affine space, not just of the larger cylinder.
theorem constant_summand_fiber_retract {n : ℕ} {I J A : Type}
    [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ)
    (k : Fin (n+1) ≃ I ⊕ J) (b t : ℂ) (g : MvPolynomial J ℂ)
    (hs : e Polynomial.X = C b + rename (fun j : J => k.symm (Sum.inr j)) g) :
    ∃ ρ : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial J ℂ, ρ g = C t ∧
      ∀ (B : Type) [CommRing B] [Algebra ℂ B] (φ : MvPolynomial J ℂ →ₐ[ℂ] B),
        φ g = algebraMap ℂ B t → φ.comp ρ = φ := by
  let i : MvPolynomial J ℂ →ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ :=
    rename (fun j : J => k.symm (Sum.inr j))
  let q : MvPolynomial (Fin (n+1)) ℂ →ₐ[ℂ] MvPolynomial J ℂ :=
    aeval fun z => Sum.elim (fun _ : I => 0) (fun j : J => X j) (k z)
  have h : q.comp i = AlgHom.id ℂ (MvPolynomial J ℂ) := by
    apply MvPolynomial.algHom_ext
    intro j
    change q (rename (fun j : J => k.symm (Sum.inr j)) (X j)) = X j
    rw [rename_X]
    simp [q]
  exact retract_level_of_split_inclusion e i q (fun p => DFunLike.congr_fun h p) b t g hs

end
end SplitConstant
```
