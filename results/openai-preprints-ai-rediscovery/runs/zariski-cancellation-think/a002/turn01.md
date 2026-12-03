```lean
private theorem rectify_unit_affine (B : Type) [CommRing B] (v : Bˣ) (b : B) :
    ∃ T : Polynomial B ≃ₐ[B] Polynomial B,
      T (Polynomial.C (v : B) * Polynomial.X + Polynomial.C b) = Polynomial.X := by
  let F : Polynomial B →ₐ[B] Polynomial B :=
    Polynomial.aeval (Polynomial.C (↑(v⁻¹) : B) * (Polynomial.X - Polynomial.C b))
  let G : Polynomial B →ₐ[B] Polynomial B :=
    Polynomial.aeval (Polynomial.C (v : B) * Polynomial.X + Polynomial.C b)
  have huv : Polynomial.C (v : B) * Polynomial.C (↑(v⁻¹) : B) = 1 := by
    rw [← map_mul] <;> simp
  have hvu : Polynomial.C (↑(v⁻¹) : B) * Polynomial.C (v : B) = 1 := by
    rw [← map_mul] <;> simp
  have hF : F (Polynomial.C (v : B) * Polynomial.X + Polynomial.C b) = Polynomial.X := by
    simp only [F, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change Polynomial.C (v : B) *
      (Polynomial.C (↑(v⁻¹) : B) * (Polynomial.X - Polynomial.C b)) +
      Polynomial.C b = Polynomial.X
    rw [← mul_assoc, huv, one_mul, sub_add_cancel]
  have hG : G (Polynomial.C (↑(v⁻¹) : B) * (Polynomial.X - Polynomial.C b)) =
      Polynomial.X := by
    simp only [G, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    change Polynomial.C (↑(v⁻¹) : B) *
      (Polynomial.C (v : B) * Polynomial.X + Polynomial.C b - Polynomial.C b) =
      Polynomial.X
    rw [add_sub_cancel_right, ← mul_assoc, hvu, one_mul]
  have hFG : F.comp G = AlgHom.id B (Polynomial B) := by
    apply Polynomial.algHom_ext
    change F (G Polynomial.X) = Polynomial.X
    simpa only [G, Polynomial.aeval_X] using hF
  have hGF : G.comp F = AlgHom.id B (Polynomial B) := by
    apply Polynomial.algHom_ext
    change G (F Polynomial.X) = Polynomial.X
    simpa only [F, Polynomial.aeval_X] using hG
  exact ⟨AlgEquiv.ofAlgHom F G hFG hGF, hF⟩

theorem cancellation_of_one_transverse_fiber
    (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [IsDomain B]
    [Algebra ℂ B] [CharZero B]
    (e : Polynomial A ≃ₐ[ℂ] Polynomial B) (c : ℂ)
    (h : IsUnit ((e.symm (Polynomial.derivative (e Polynomial.X))).eval
      (algebraMap ℂ A c))) :
    (∃ (v : Bˣ) (b : B),
      e Polynomial.X = Polynomial.C (v : B) * Polynomial.X + Polynomial.C b) ∧
      Nonempty (A ≃ₐ[ℂ] B) := by
  let s := e Polynomial.X
  let d := Polynomial.derivative s
  let cA := algebraMap ℂ A c
  let cB := algebraMap ℂ B c
  let u := (e.symm d).eval cA
  let U := e (Polynomial.C u)
  -- Lift the unit from the fiber through A. Its lift is a unit in B[t].
  have hU : IsUnit U := (h.map Polynomial.C).map e.toRingHom
  have hUdeg : U.natDegree = 0 := by
    have hU0 := hU.ne_zero
    obtain ⟨w, hw⟩ := hU
    have hm : U * (↑(w⁻¹) : Polynomial B) = 1 := by simp [← hw]
    have hi : (↑(w⁻¹) : Polynomial B) ≠ 0 := Units.ne_zero _
    have hh := congrArg Polynomial.natDegree hm
    rw [Polynomial.natDegree_mul hU0 hi, Polynomial.natDegree_one] at hh
    omega
  have hdiv : s - Polynomial.C cB ∣ d - U := by
    have hf : Polynomial.X - Polynomial.C cA ∣ e.symm d - Polynomial.C u := by
      apply Polynomial.dvd_iff_isRoot.mpr
      simp [Polynomial.IsRoot, u]
    obtain ⟨q, hq⟩ := hf
    refine ⟨e q, ?_⟩
    have hc : e (Polynomial.C cA) = Polynomial.C cB := e.commutes c
    simpa only [map_sub, map_mul, e.apply_symm_apply, hc] using congrArg e hq
  have hd0 : d ≠ 0 := by
    intro hz
    exact hU.ne_zero (by simp [U, u, hz])
  have hspos : 0 < s.natDegree := by
    by_contra! hh
    have hz : s.natDegree = 0 := by omega
    apply hd0
    change Polynomial.derivative s = 0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.derivative_C]
  have hder : d.natDegree < s.natDegree := by
    change s.derivative.natDegree < s.natDegree
    have hsne := Nat.ne_of_gt hspos
    first | apply Polynomial.natDegree_derivative_lt <;> assumption | exact?
  have hsle : s.natDegree ≤ (s - Polynomial.C cB).natDegree := by
    simpa using Polynomial.natDegree_add_le (s - Polynomial.C cB) (Polynomial.C cB)
  have hdu : d = U := by
    by_contra hn
    have hl := Polynomial.natDegree_le_of_dvd hdiv (sub_ne_zero.mpr hn)
    have hr := Polynomial.natDegree_sub_le d U
    omega
  have hdC : s.derivative = Polynomial.C (U.coeff 0) :=
    hdu.trans (Polynomial.eq_C_of_natDegree_eq_zero hUdeg)
  let r := s - Polynomial.C (U.coeff 0) * Polynomial.X
  let b := r.coeff 0
  have hdr : r.derivative = 0 := by
    simp [r, Polynomial.derivative_sub, Polynomial.derivative_mul, hdC]
  have he : s - Polynomial.C (U.coeff 0) * Polynomial.X = Polynomial.C b :=
    Polynomial.eq_C_of_derivative_eq_zero hdr
  have hcoeff : IsUnit (U.coeff 0) := hU.map Polynomial.constantCoeff
  obtain ⟨v, hv⟩ := hcoeff
  have hform : s = Polynomial.C (v : B) * Polynomial.X + Polynomial.C b := by
    rw [hv]
    linear_combination he
  refine ⟨⟨v, b, hform⟩, ?_⟩
  obtain ⟨T, hT⟩ := rectify_unit_affine B v b
  apply qc_descend (e.trans (T.restrictScalars ℂ))
  change T s = Polynomial.X
  simpa only [hform] using hT
```
