```lean
open scoped Polynomial

theorem exchange_graph_divisor_of_straight_axis
    {A : Type*} [CommRing A] [IsDomain A] (a : A) (Q : (A[X])[X])
    (e : ((A[X])[X] ⧸ Ideal.span
      {Polynomial.X - Polynomial.C (Polynomial.C a * Polynomial.X) * Q}) ≃ₐ[A] A[X]) :
    ∃ r : A[X], Polynomial.X - Polynomial.C (Polynomial.C a * Polynomial.X) * Q ∣
      Polynomial.X - Polynomial.C r := by
  let F : (A[X])[X] := Polynomial.X - Polynomial.C (Polynomial.C a * Polynomial.X) * Q
  let I := Ideal.span {F}
  let f := e.toAlgHom.comp (Ideal.Quotient.mkₐ A I)
  let b : A[X] →ₐ[A] A[X] := f.comp Polynomial.CAlgHom
  let y := b Polynomial.X
  let z := f Polynomial.X
  have hfC (p : A[X]) : f (Polynomial.C p) = b p := rfl
  have hbC (s : A) : b (Polynomial.C s) = Polynomial.C s := b.commutes s
  have hs : Function.Surjective f :=
    e.surjective.comp (Ideal.Quotient.mkₐ_surjective A I)
  have ker (p : (A[X])[X]) : f p = 0 ↔ F ∣ p := by
    change e (Ideal.Quotient.mk I p) = 0 ↔ _
    rw [← map_zero e, e.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton
  have hny : ¬ IsUnit y := by
    intro hu
    obtain ⟨d, hd⟩ := (hu.dvd : y ∣ 1)
    obtain ⟨D, rfl⟩ := hs d
    have hm : f (Polynomial.C (Polynomial.X : A[X]) * D - 1) = 0 := by
      rw [map_sub, map_mul, map_one]
      exact sub_eq_zero.mpr hd.symm
    obtain ⟨j, hj⟩ := (ker _).mp hm
    let o : (A[X])[X] →+* A :=
      (Polynomial.evalRingHom (0 : A)).comp (Polynomial.evalRingHom (0 : A[X]))
    have h := congrArg o hj
    simpa [o, F] using h
  have hyz : y ∣ z := by
    have h := (ker F).mpr dvd_rfl
    change f (Polynomial.X - Polynomial.C (Polynomial.C a * Polynomial.X) * Q) = 0 at h
    rw [map_sub, map_mul, sub_eq_zero] at h
    change z = b (Polynomial.C a * Polynomial.X) * f Q at h
    rw [map_mul] at h
    exact ⟨b (Polynomial.C a) * f Q, h.trans (by dsimp only [y]; ring)⟩
  obtain ⟨L, hL⟩ := hs Polynomial.X
  let s := (L.coeff 0).coeff 0
  have h₁ := congrArg f (Polynomial.X_mul_divX_add L)
  rw [map_add, map_mul, hfC, hL] at h₁
  change z * f L.divX + b (L.coeff 0) = Polynomial.X at h₁
  have h₂ := congrArg b (Polynomial.X_mul_divX_add (L.coeff 0))
  rw [map_add, map_mul, hbC] at h₂
  change y * b (L.coeff 0).divX + Polynomial.C s = b (L.coeff 0) at h₂
  obtain ⟨j, hj⟩ := hyz
  have hdiv : y ∣ Polynomial.X - Polynomial.C s := by
    refine ⟨j * f L.divX + b (L.coeff 0).divX, ?_⟩
    rw [← h₁, ← h₂, hj]
    ring
  obtain ⟨d, hd⟩ := hdiv
  obtain ⟨c, _, rfl⟩ := Polynomial.isUnit_iff.mp
    (((Polynomial.irreducible_X_sub_C s).isUnit_or_isUnit hd).resolve_left hny)
  let v : A[X] := Polynomial.X * Polynomial.C c + Polynomial.C s
  have hv : b v = Polynomial.X := by
    change b (_ * _ + _) = Polynomial.X
    rw [map_add, map_mul, hbC, hbC]
    exact (sub_eq_iff_eq_add.mp hd).symm
  have hsect : b.comp (Polynomial.aeval v) = AlgHom.id A _ := by
    apply Polynomial.algHom_ext
    change b (Polynomial.aeval v Polynomial.X) = Polynomial.X
    rwa [Polynomial.aeval_X]
  let r := Polynomial.aeval v z
  have hr : b r = z := DFunLike.congr_fun hsect z
  refine ⟨r, (ker _).mp ?_⟩
  rw [map_sub, hfC, hr]
  exact sub_self z
```
