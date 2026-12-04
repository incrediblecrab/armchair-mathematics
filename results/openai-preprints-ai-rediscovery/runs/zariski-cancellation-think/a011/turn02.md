```lean
theorem cylinder_of_stably_rectified_hypersurface
    {R : Type} [CommRing R] [Algebra ℂ R] (s : R)
    (e : Polynomial R ≃ₐ[ℂ] Polynomial R)
    (he : e (Polynomial.C s) = Polynomial.X) :
    ∃ E : Polynomial (R ⧸ Ideal.span ({s} : Set R)) ≃ₐ[ℂ] R,
      E Polynomial.X = (e Polynomial.X).coeff 0 := by
  let I := Ideal.span ({s} : Set R)
  let B := R ⧸ I
  let π : R →ₐ[ℂ] B :=
    { Ideal.Quotient.mk I with commutes' := fun _ => rfl }
  have hπ : π s = 0 := by
    change Ideal.Quotient.mk I s = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (show s ∈ ({s} : Set R) by simp))
  have hsurj : Function.Surjective π := by
    change Function.Surjective (Ideal.Quotient.mk I)
    first | exact Ideal.Quotient.mk_surjective | exact Ideal.Quotient.mk_surjective I
  let ε : Polynomial R →ₐ[ℂ] R :=
    { Polynomial.constantCoeff with
      commutes' := fun c => by simp [Polynomial.algebraMap_apply] }
  let H := ε.comp e.toAlgHom
  let H₀ := H.comp (Polynomial.CAlgHom : R →ₐ[ℂ] Polynomial R)
  have hs : H₀ s = 0 := by
    change ε (e (Polynomial.C s)) = 0
    rw [he]
    exact Polynomial.coeff_X_zero
  have hI : I ≤ RingHom.ker H₀.toRingHom := by
    refine Ideal.span_le.mpr ?_
    intro r hr
    obtain rfl : r = s := Set.mem_singleton_iff.mp hr
    exact hs
  let J : B →ₐ[ℂ] R :=
    { Ideal.Quotient.lift I H₀.toRingHom (fun _ hr => hI hr) with
      commutes' := fun c => H₀.commutes c }
  have Jπ (r : R) : J (π r) = H₀ r := rfl
  let Q : Polynomial R →ₐ[ℂ] Polynomial B :=
    Polynomial.eval₂AlgHom ((Polynomial.CAlgHom : B →ₐ[ℂ] Polynomial B).comp π)
      Polynomial.X (fun _ => Commute.all _ _)
  have QC (r : R) : Q (Polynomial.C r) = Polynomial.C (π r) := by
    simp [Q, Polynomial.eval₂AlgHom_apply]
  have QX : Q Polynomial.X = Polynomial.X := by
    simp [Q, Polynomial.eval₂AlgHom_apply]
  let F : Polynomial B →ₐ[ℂ] R :=
    Polynomial.eval₂AlgHom J (H Polynomial.X) (fun _ => Commute.all _ _)
  have FC (b : B) : F (Polynomial.C b) = J b := by
    simp [F, Polynomial.eval₂AlgHom_apply]
  have FX : F Polynomial.X = H Polynomial.X := by
    simp [F, Polynomial.eval₂AlgHom_apply]
  have hFQ : F.comp Q = H := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro r
      change F (Q (Polynomial.C r)) = H (Polynomial.C r)
      rw [QC, FC]
      exact Jπ r
    · change F (Q Polynomial.X) = H Polynomial.X
      rw [QX, FX]
  have FQ (p : Polynomial R) : F (Q p) = H p :=
    congrArg (fun u : Polynomial R →ₐ[ℂ] R => u p) hFQ
  let L := Q.comp e.symm.toAlgHom
  let G := L.comp (Polynomial.CAlgHom : R →ₐ[ℂ] Polynomial R)
  have LX : L Polynomial.X = 0 := by
    change Q (e.symm Polynomial.X) = 0
    rw [← he, e.symm_apply_apply, QC, hπ, map_zero]
  have drop (p : Polynomial R) : L (Polynomial.C (ε p)) = L p := by
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := p)
    have h := congrArg L hq
    rw [map_sub, map_mul, LX, zero_mul, sub_eq_zero] at h
    exact h.symm
  have GFQ (p : Polynomial R) : G (F (Q p)) = Q p := by
    rw [FQ]
    change L (Polynomial.C (ε (e p))) = Q p
    exact (drop (e p)).trans (congrArg Q (e.symm_apply_apply p))
  refine ⟨AlgEquiv.ofAlgHom F G ?_ ?_, ?_⟩
  · apply AlgHom.ext
    intro r
    change F (Q (e.symm (Polynomial.C r))) = r
    rw [FQ]
    change ε (e (e.symm (Polynomial.C r))) = r
    rw [e.apply_symm_apply]
    exact Polynomial.coeff_C_zero
  · apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro b
      obtain ⟨r, rfl⟩ := hsurj b
      change G (F (Polynomial.C (π r))) = Polynomial.C (π r)
      simpa only [QC] using GFQ (Polynomial.C r)
    · change G (F Polynomial.X) = Polynomial.X
      simpa only [QX] using GFQ Polynomial.X
  · exact FX
```
