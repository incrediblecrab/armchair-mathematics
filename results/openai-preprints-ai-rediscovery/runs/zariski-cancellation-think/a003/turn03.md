```lean
open MvPolynomial

noncomputable def sectionProjection {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
  e.toAlgHom.comp (Polynomial.CAlgHom.comp ((qc_cc A).comp e.symm.toAlgHom))

private theorem descend_of_variable_divisor {A B : Type} [CommRing A] [Algebra ℂ A]
    [Nontrivial A] [CommRing B] [IsDomain B] [Algebra ℂ B]
    (F : Polynomial A ≃ₐ[ℂ] Polynomial B)
    (hd : F Polynomial.X ∣ Polynomial.X) : Nonempty (A ≃ₐ[ℂ] B) := by
  obtain ⟨p, hp⟩ := hd
  have hn : ¬IsUnit (F Polynomial.X) := by
    intro hu
    have hX : IsUnit (Polynomial.X : Polynomial A) := by
      simpa using hu.map F.symm.toRingHom
    have h0 := hX.map (qc_cc A)
    rw [show qc_cc A Polynomial.X = 0 from Polynomial.coeff_X_zero] at h0
    exact not_isUnit_zero h0
  have hir : Irreducible (Polynomial.X : Polynomial B) := by
    first | exact Polynomial.irreducible_X | exact?
  have hu : IsUnit p := (hir.isUnit_or_isUnit hp).resolve_left hn
  let H := (qc_cc B).comp F.toAlgHom
  let K := (qc_cc A).comp F.symm.toAlgHom
  have hH : H Polynomial.X = 0 := by
    have hz : qc_cc B (F Polynomial.X) * qc_cc B p = 0 := by
      rw [← map_mul, ← hp]
      exact Polynomial.coeff_X_zero
    exact (mul_eq_zero.mp hz).resolve_right (hu.map (qc_cc B)).ne_zero
  have hK : K Polynomial.X = 0 := by
    rw [hp, map_mul]
    change qc_cc A (F.symm (F Polynomial.X)) * _ = 0
    rw [F.symm_apply_apply, show qc_cc A Polynomial.X = 0 from Polynomial.coeff_X_zero,
      zero_mul]
  refine ⟨AlgEquiv.ofAlgHom (H.comp Polynomial.CAlgHom) (K.comp Polynomial.CAlgHom) ?_ ?_⟩
  · ext b
    change H (Polynomial.C (qc_cc A (F.symm (Polynomial.C b)))) = b
    rw [qc_drop H hH]
    change qc_cc B (F (F.symm (Polynomial.C b))) = b
    rw [F.apply_symm_apply]
    exact Polynomial.coeff_C_zero
  · ext a
    change K (Polynomial.C (qc_cc B (F (Polynomial.C a)))) = a
    rw [qc_drop K hK]
    change qc_cc A (F.symm (F (Polynomial.C a))) = a
    rw [F.symm_apply_apply]
    exact Polynomial.coeff_C_zero

/-- Cancellation holds if the nonlinear terms of the zero-section projection
depend only on coordinates of strictly smaller weight. The linear terms may
mix coordinates of arbitrary weights. -/
theorem cancellation_of_filtered_section_projection
    (n : ℕ) (A : Type) [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (w : Fin (n + 1) → ℕ)
    (hshape : ∀ i, ∃ p : MvPolynomial {j : Fin (n + 1) // w j < w i} ℂ,
      ∃ c : Fin (n + 1) → ℂ,
        X i - sectionProjection e (X i) =
          rename (fun j : {k : Fin (n + 1) // w k < w i} => j.val) p +
            ∑ j, C (c j) * X j) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  classical
  let R := MvPolynomial (Fin (n + 1)) ℂ
  let ρ := sectionProjection e
  letI : Nontrivial A := (e.toAlgHom.toRingHom.comp Polynomial.C).domain_nontrivial
  have cc (a : A) : qc_cc A (Polynomial.C a) = a := Polynomial.coeff_C_zero
  have idem (p : R) : ρ (ρ p) = ρ p := by
    change e (Polynomial.C (qc_cc A (e.symm (e (Polynomial.C (qc_cc A (e.symm p))))))) =
      e (Polynomial.C (qc_cc A (e.symm p)))
    rw [e.symm_apply_apply, cc]
  have hmoved : ∃ i, ρ (X i) ≠ X i := by
    by_contra! h
    have hid : ρ = AlgHom.id ℂ R := by
      apply MvPolynomial.algHom_ext
      exact h
    have he := DFunLike.congr_fun hid (e Polynomial.X)
    change e (Polynomial.C (qc_cc A (e.symm (e Polynomial.X)))) = e Polynomial.X at he
    have hx := (e.injective he).symm
    rw [e.symm_apply_apply, show qc_cc A Polynomial.X = 0 from Polynomial.coeff_X_zero,
      map_zero] at hx
    exact Polynomial.X_ne_zero hx
  let W (d : ℕ) := ∃ k, w k = d ∧ ρ (X k) ≠ X k
  have hW : ∃ d, W d := by
    obtain ⟨k, hk⟩ := hmoved
    exact ⟨w k, k, rfl, hk⟩
  obtain ⟨i, hwi, hi⟩ := Nat.find_spec hW
  have hmin (k : Fin (n + 1)) (hk : w k < w i) : ρ (X k) = X k := by
    by_contra hne
    have hle := Nat.find_min' hW (show W (w k) from ⟨k, rfl, hne⟩)
    omega
  let I := {k : Fin (n + 1) // w k < w i}
  let g : R := X i - ρ (X i)
  have hg : g ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
  have hz : ρ g = 0 := by simp [g, idem]
  obtain ⟨p, c, he⟩ := hshape i
  change g = rename (fun k : I => k.val) p + ∑ k, C (c k) * X k at he
  have hfix (q : MvPolynomial I ℂ) :
      ρ (rename (fun k : I => k.val) q) = rename (fun k : I => k.val) q := by
    have hh : ρ.comp (rename (fun k : I => k.val)) = rename (fun k : I => k.val) := by
      apply MvPolynomial.algHom_ext
      intro k
      change ρ (rename (fun k : I => k.val) (X k)) = rename (fun k : I => k.val) (X k)
      rw [rename_X]
      exact hmin k.val k.property
    exact DFunLike.congr_fun hh q
  obtain ⟨j, hj, hc⟩ : ∃ j, w i ≤ w j ∧ c j ≠ 0 := by
    by_contra hn
    have ht (k : Fin (n + 1)) : ρ (C (c k) * X k) = C (c k) * X k := by
      by_cases hk : w k < w i
      · rw [map_mul, show ρ (C (c k)) = C (c k) from ρ.commutes _, hmin k hk]
      · have hck : c k = 0 := by
          by_contra hne
          exact hn ⟨k, by omega, hne⟩
        simp [hck]
    have hself : ρ g = g := by simp only [he, map_add, map_sum, hfix, ht]
    exact hg (hself.symm.trans hz)
  have hd (q : MvPolynomial I ℂ) : pderiv j (rename (fun k : I => k.val) q) = 0 := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a k ha =>
      have hkj : k.val ≠ j := by
        intro hk
        have hlt := k.property
        change w k.val < w i at hlt
        rw [hk] at hlt
        omega
      simp [Derivation.leibniz, smul_eq_mul, ha, pderiv_X, Pi.single_apply, hkj, Ne.symm hkj]
  have hgrad : pderiv j g = C (c j) := by
    rw [he, map_add, hd, zero_add]
    simp [Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply, mul_ite]
  let v : Fin (n + 1) → ℂ := Pi.single j (c j)⁻¹
  have hv : (∑ k, C (v k) * pderiv k g) = 1 := by
    rw [Finset.sum_eq_single j]
    · simp [v, hgrad, ← map_mul, hc]
    · intro k _ hkj
      simp [v, Pi.single_eq_of_ne hkj]
    · simp
  obtain ⟨E, hE⟩ := qc_rectify g v hv
  obtain ⟨t, ht⟩ := Polynomial.X_dvd_sub_C (p := e.symm (X i))
  have hprod : g = e Polynomial.X * e t := by
    apply e.symm.injective
    change e.symm (X i - e (Polynomial.C (qc_cc A (e.symm (X i))))) =
      e.symm (e Polynomial.X * e t)
    rw [map_sub, map_mul, e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply]
    exact ht
  apply descend_of_variable_divisor (e.trans E)
  refine ⟨E (e t), ?_⟩
  change Polynomial.X = E (e Polynomial.X) * E (e t)
  rw [← map_mul, ← hprod, hE]
```
