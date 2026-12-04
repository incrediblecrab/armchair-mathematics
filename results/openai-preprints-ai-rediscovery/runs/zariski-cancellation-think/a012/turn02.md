```lean
open Polynomial in
theorem cancellation_of_transverse_coordinate
    {A B : Type} [CommRing A] [IsDomain A] [CharZero A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B]
    (e : Polynomial A ≃ₐ[ℂ] Polynomial B)
    (h : IsUnit ((e (derivative (e.symm Polynomial.X))).coeff 0)) :
    Nonempty (A ≃ₐ[ℂ] B) := by
  classical
  let p : Polynomial A := e.symm Polynomial.X
  let b : B := (e p.derivative).coeff 0
  let u : Polynomial A := e.symm (Polynomial.C b)
  have hb : IsUnit b := h
  have hu : IsUnit u :=
    (hb.map (Polynomial.C : B →+* Polynomial B)).map e.symm.toRingEquiv.toRingHom
  have hdiv : p ∣ p.derivative - u := by
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := e p.derivative)
    refine ⟨e.symm q, ?_⟩
    simpa only [map_sub, map_mul, e.symm_apply_apply] using congrArg e.symm hq
  have hdu : u.natDegree = 0 := by
    obtain ⟨v, hv⟩ := hu
    have hn := Polynomial.natDegree_mul v.ne_zero (v⁻¹).ne_zero
    have hm : (v : Polynomial A) * (↑(v⁻¹) : Polynomial A) = 1 := v.mul_inv
    rw [hm, natDegree_one] at hn
    rw [← hv]
    omega
  have hp : 0 < p.natDegree := by
    by_contra! hn
    have he : p = Polynomial.C (p.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hz : p.derivative = 0 := by rw [he, derivative_C]
    exact hu.ne_zero (by simp [u, b, hz])
  have hder : p.derivative = u := by
    apply sub_eq_zero.mp
    by_contra hn
    have hl := Polynomial.natDegree_le_of_dvd hdiv hn
    have hs := Polynomial.natDegree_sub_le p.derivative u
    have hd : p.derivative.natDegree < p.natDegree := by
      rw [Polynomial.natDegree_derivative]
      omega
    omega
  obtain ⟨a, ha⟩ := hu.map (Polynomial.constantCoeff : Polynomial A →+* A)
  have hlin : p.derivative = Polynomial.C (a : A) := by
    rw [hder, ha]
    exact eq_C_of_natDegree_eq_zero hdu
  let d := (p - Polynomial.C (a : A) * Polynomial.X).coeff 0
  have hd : p = Polynomial.C (a : A) * Polynomial.X + Polynomial.C d := by
    have hz : derivative (p - Polynomial.C (a : A) * Polynomial.X) = 0 := by
      simp [derivative_sub, derivative_mul, hlin]
    have he := Polynomial.eq_C_of_derivative_eq_zero hz
    change p - Polynomial.C (a : A) * Polynomial.X = Polynomial.C d at he
    linear_combination he
  let F : Polynomial A →ₐ[A] Polynomial A := Polynomial.aeval p
  let G : Polynomial A →ₐ[A] Polynomial A :=
    Polynomial.aeval (Polynomial.C (↑(a⁻¹) : A) * (Polynomial.X - Polynomial.C d))
  have hFG : F.comp G = AlgHom.id A _ := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro c
      change F (G (Polynomial.C c)) = Polynomial.C c
      exact (congrArg F (G.commutes c)).trans (F.commutes c)
    · change F (G Polynomial.X) = Polynomial.X
      simp only [F, G, Polynomial.aeval_X, map_mul, map_sub, Polynomial.aeval_C]
      change Polynomial.C (↑(a⁻¹) : A) * (p - Polynomial.C d) = Polynomial.X
      rw [hd, add_sub_cancel_right, ← mul_assoc, ← map_mul]
      simp
  have hGF : G.comp F = AlgHom.id A _ := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro c
      change G (F (Polynomial.C c)) = Polynomial.C c
      exact (congrArg G (F.commutes c)).trans (G.commutes c)
    · change G (F Polynomial.X) = Polynomial.X
      rw [show F Polynomial.X = p from Polynomial.aeval_X p, hd, map_add, map_mul]
      simp only [G, Polynomial.aeval_C, Polynomial.aeval_X]
      change Polynomial.C (a : A) *
        (Polynomial.C (↑(a⁻¹) : A) * (Polynomial.X - Polynomial.C d)) +
        Polynomial.C d = Polynomial.X
      rw [← mul_assoc, ← map_mul]
      simp
  let φ := (AlgEquiv.ofAlgHom F G hFG hGF).restrictScalars ℂ
  apply qc_descend (φ.trans e)
  change e (Polynomial.aeval p Polynomial.X) = Polynomial.X
  rw [Polynomial.aeval_X]
  exact e.apply_symm_apply _
```
