```lean
namespace SplitStraighten

open MvPolynomial

variable {I J : Type} {n : ℕ}

private def leftVar (k : Fin (n+1) ≃ I ⊕ J) (i : I) := k.symm (Sum.inl i)
private def rightVar (k : Fin (n+1) ≃ I ⊕ J) (j : J) := k.symm (Sum.inr j)

private noncomputable def extendLeft (k : Fin (n+1) ≃ I ⊕ J)
    (H : MvPolynomial I ℂ →ₐ[ℂ] MvPolynomial I ℂ) :
    MvPolynomial (Fin (n+1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ :=
  aeval fun z => Sum.elim (fun i => rename (leftVar k) (H (X i)))
    (fun j => X (rightVar k j)) (k z)

private theorem ext_Xl (k : Fin (n+1) ≃ I ⊕ J) (H) (i : I) :
    extendLeft k H (X (leftVar k i)) = rename (leftVar k) (H (X i)) := by
  simp [extendLeft, leftVar]

private theorem ext_Xr (k : Fin (n+1) ≃ I ⊕ J) (H) (j : J) :
    extendLeft k H (X (rightVar k j)) = X (rightVar k j) := by
  simp [extendLeft, rightVar]

private theorem ext_l (k : Fin (n+1) ≃ I ⊕ J) (H) (p : MvPolynomial I ℂ) :
    extendLeft k H (rename (leftVar k) p) = rename (leftVar k) (H p) := by
  change ((extendLeft k H).comp (rename (leftVar k))) p =
    ((rename (leftVar k)).comp H) p
  apply DFunLike.congr_fun _ p
  apply MvPolynomial.algHom_ext
  intro i
  simp [ext_Xl]

private theorem ext_r (k : Fin (n+1) ≃ I ⊕ J) (H) (p : MvPolynomial J ℂ) :
    extendLeft k H (rename (rightVar k) p) = rename (rightVar k) p := by
  change ((extendLeft k H).comp (rename (rightVar k))) p = _
  apply DFunLike.congr_fun _ p
  apply MvPolynomial.algHom_ext
  intro j
  simp [ext_Xr]

private theorem ext_inverse (k : Fin (n+1) ≃ I ⊕ J)
    (H : MvPolynomial I ℂ ≃ₐ[ℂ] MvPolynomial I ℂ) :
    (extendLeft k H.toAlgHom).comp (extendLeft k H.symm.toAlgHom) = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext
  intro z
  rcases k.symm.surjective z with ⟨i | j, rfl⟩
  · change extendLeft k H.toAlgHom (extendLeft k H.symm.toAlgHom (X (leftVar k i))) = _
    rw [ext_Xl, ext_l]
    change rename (leftVar k) (H (H.symm (X i))) = X (leftVar k i)
    rw [H.apply_symm_apply, rename_X]
  · change extendLeft k H.toAlgHom (extendLeft k H.symm.toAlgHom (X (rightVar k j))) = _
    rw [ext_Xr, ext_Xr]
    rfl

private theorem right_pd (k : Fin (n+1) ≃ I ⊕ J) (i : I) (p : MvPolynomial J ℂ) :
    pderiv (leftVar k i) (rename (rightVar k) p) = 0 := by
  classical
  have hn (j : J) : leftVar k i ≠ rightVar k j := by
    intro h
    have h' : (Sum.inl i : I ⊕ J) = Sum.inr j := k.symm.injective h
    cases h'
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp [Derivation.leibniz, hp, pderiv_X, Ne.symm (hn j)]

theorem cancellation_of_split_coordinate
    (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ)
    (k : Fin (n+1) ≃ I ⊕ J) (f : MvPolynomial I ℂ) (g : MvPolynomial J ℂ)
    (hs : e Polynomial.X =
      rename (fun i => k.symm (Sum.inl i)) f + rename (fun j => k.symm (Sum.inr j)) g)
    (H : MvPolynomial I ℂ ≃ₐ[ℂ] MvPolynomial I ℂ) (i : I) (hf : H f = X i) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  classical
  let L := AlgEquiv.ofAlgHom (extendLeft k H.toAlgHom) (extendLeft k H.symm.toAlgHom)
    (ext_inverse k H) (ext_inverse k H.symm)
  let e' := e.trans L
  have he : e' Polynomial.X = X (leftVar k i) + rename (rightVar k) g := by
    change extendLeft k H.toAlgHom (e Polynomial.X) = _
    change e Polynomial.X = rename (leftVar k) f + rename (rightVar k) g at hs
    rw [hs, map_add, ext_l, ext_r]
    change rename (leftVar k) (H f) + _ = _
    rw [hf, rename_X]
  have hd : pderiv (leftVar k i) (e' Polynomial.X) = 1 := by
    rw [he, map_add, right_pd, add_zero]
    simp [pderiv_X]
  let v : Fin (n+1) → ℂ := fun z => if z = leftVar k i then 1 else 0
  have hv : (∑ z, C (v z) * pderiv z (e' Polynomial.X)) = 1 := by
    simp [v, apply_ite C, ite_mul, hd]
  obtain ⟨E, hE⟩ := qc_rectify _ v hv
  exact qc_descend (e'.trans E) hE

theorem cancellation_of_either_split_coordinate
    (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n+1)) ℂ)
    (k : Fin (n+1) ≃ I ⊕ J) (f : MvPolynomial I ℂ) (g : MvPolynomial J ℂ)
    (hs : e Polynomial.X =
      rename (fun i => k.symm (Sum.inl i)) f + rename (fun j => k.symm (Sum.inr j)) g)
    (h : (∃ (H : MvPolynomial I ℂ ≃ₐ[ℂ] MvPolynomial I ℂ) (i : I), H f = X i) ∨
         (∃ (H : MvPolynomial J ℂ ≃ₐ[ℂ] MvPolynomial J ℂ) (j : J), H g = X j)) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  rcases h with ⟨H, i, hi⟩ | ⟨H, j, hj⟩
  · exact cancellation_of_split_coordinate A e k f g hs H i hi
  · exact cancellation_of_split_coordinate A e (k.trans (Equiv.sumComm I J)) g f
      (hs.trans (add_comm _ _)) H j hj

end SplitStraighten
```
