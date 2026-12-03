```lean
theorem split_polynomial_factor_of_base_slice
    (A B : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (e : Polynomial A ≃ₐ[ℂ] Polynomial B)
    (u : B) (hu : (e.symm (Polynomial.C u)).derivative = 1) :
    ∃ (K : Subalgebra ℂ A) (q : B →ₐ[ℂ] K),
      Function.Surjective q ∧ (∀ b : B, q b = 0 ↔ u ∣ b) ∧
      ∃ g : A ≃ₐ[ℂ] Polynomial K, ∀ z : K, g (z : A) = Polynomial.C z := by
  let y := e.symm (Polynomial.C u)
  let r := y - Polynomial.X
  have hr : r.derivative = 0 := by
    simp [r, y, Polynomial.derivative_sub, hu]
  let a := r.coeff 0
  have hy : y - Polynomial.X = Polynomial.C a :=
    Polynomial.eq_C_of_derivative_eq_zero hr
  have hy' : y = Polynomial.X + Polynomial.C a := by linear_combination hy
  let E := ((Polynomial.algEquivAevalXAddC a).restrictScalars ℂ).trans e
  have hE : E Polynomial.X = Polynomial.C u := by
    change e (Polynomial.algEquivAevalXAddC a Polynomial.X) = Polynomial.C u
    rw [Polynomial.algEquivAevalXAddC_apply, Polynomial.aeval_X, ← hy']
    exact e.apply_symm_apply _

  let H := (qc_cc A).comp E.symm.toAlgHom
  let f : B →ₐ[ℂ] A := H.comp Polynomial.CAlgHom
  let K := f.range
  let q : B →ₐ[ℂ] K := f.codRestrict K (fun b => ⟨b, rfl⟩)
  have hsurj : Function.Surjective q := by
    intro z
    obtain ⟨b, hb⟩ := z.property
    exact ⟨b, Subtype.ext hb⟩
  have hqu : q u = 0 := by
    apply Subtype.ext
    change qc_cc A (E.symm (Polynomial.C u)) = 0
    rw [← hE, E.symm_apply_apply]
    exact Polynomial.coeff_X_zero
  have hker (b : B) : q b = 0 ↔ u ∣ b := by
    constructor
    · intro hz
      have hz' : qc_cc A (E.symm (Polynomial.C b)) = 0 :=
        congrArg (fun z : K => (z : A)) hz
      obtain ⟨p, hp⟩ := Polynomial.X_dvd_sub_C (p := E.symm (Polynomial.C b))
      change E.symm (Polynomial.C b) - Polynomial.C (qc_cc A (E.symm (Polynomial.C b))) =
        Polynomial.X * p at hp
      rw [hz', map_zero, sub_zero] at hp
      have hh := congrArg E hp
      rw [E.apply_symm_apply, map_mul, hE] at hh
      refine ⟨qc_cc B (E p), ?_⟩
      have hcc (t : B) : qc_cc B (Polynomial.C t) = t := Polynomial.coeff_C_zero
      simpa only [map_mul, hcc] using congrArg (qc_cc B) hh
    · rintro ⟨t, rfl⟩
      rw [map_mul, hqu, zero_mul]

  let G : Polynomial B →ₐ[ℂ] Polynomial K :=
    Polynomial.eval₂AlgHom (Polynomial.CAlgHom.comp q) Polynomial.X
      (fun _ => Commute.all _ _)
  have GC (b : B) : G (Polynomial.C b) = Polynomial.C (q b) := by
    simp [G, Polynomial.eval₂AlgHom_apply]
  have GX : G Polynomial.X = Polynomial.X := by
    simp [G, Polynomial.eval₂AlgHom_apply]
  let F := G.comp E.toAlgHom
  have hF : F Polynomial.X = 0 := by
    change G (E Polynomial.X) = 0
    rw [hE, GC, hqu, map_zero]
  let g : A →ₐ[ℂ] Polynomial K := F.comp Polynomial.CAlgHom
  let k : Polynomial K →ₐ[ℂ] A :=
    Polynomial.eval₂AlgHom K.val (H Polynomial.X) (fun _ => Commute.all _ _)
  have kC (z : K) : k (Polynomial.C z) = (z : A) := by
    simp [k, Polynomial.eval₂AlgHom_apply]
  have kX : k Polynomial.X = H Polynomial.X := by
    simp [k, Polynomial.eval₂AlgHom_apply]
  have hkG : k.comp G = H := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro b
      exact (congrArg k (GC b)).trans (kC (q b))
    · exact (congrArg k GX).trans kX
  have hgH (p : Polynomial B) : g (H p) = G p := by
    change F (Polynomial.C (qc_cc A (E.symm p))) = G p
    rw [qc_drop F hF]
    change G (E (E.symm p)) = G p
    rw [E.apply_symm_apply]
  have hgK (z : K) : g (z : A) = Polynomial.C z := by
    obtain ⟨b, rfl⟩ := hsurj z
    exact (hgH (Polynomial.C b)).trans (GC b)
  have hgk : g.comp k = AlgHom.id ℂ (Polynomial K) := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro z
      exact (congrArg g (kC z)).trans (hgK z)
    · exact (congrArg g kX).trans ((hgH Polynomial.X).trans GX)
  have hkg : k.comp g = AlgHom.id ℂ A := by
    apply AlgHom.ext
    intro t
    change (k.comp G) (E (Polynomial.C t)) = t
    rw [hkG]
    change qc_cc A (E.symm (E (Polynomial.C t))) = t
    rw [E.symm_apply_apply]
    exact Polynomial.coeff_C_zero
  exact ⟨K, q, hsurj, hker, AlgEquiv.ofAlgHom g k hgk hkg, hgK⟩
```
