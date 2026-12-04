```lean
open MvPolynomial
open scoped Polynomial

private theorem exchange_quotient_in_chart
    {U V B : Type} [CommRing U] [CommRing V] [CommRing B]
    [Algebra ℂ U] [Algebra ℂ V] [Algebra ℂ B]
    (θ : U ≃ₐ[ℂ] V) (w : U) (f : V →ₐ[ℂ] B) (hs : Function.Surjective f)
    (hk : ∀ v, f v = 0 ↔ θ w ∣ v) :
    Nonempty ((U ⧸ Ideal.span {w}) ≃ₐ[ℂ] B) := by
  let g := f.comp θ.toAlgHom
  have ker (u : U) : g u = 0 ↔ w ∣ u := by
    change f (θ u) = 0 ↔ w ∣ u
    rw [hk]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨θ.symm v, θ.injective ?_⟩
      rwa [map_mul, AlgEquiv.apply_symm_apply]
    · exact fun h => map_dvd θ h
  let I : Ideal U := Ideal.span {w}
  let π := Ideal.Quotient.mkₐ ℂ I
  have kill (u : U) (hu : u ∈ I) : g u = 0 :=
    (ker u).mpr (Ideal.mem_span_singleton.mp hu)
  let L := Ideal.Quotient.liftₐ I g kill
  have hL (u : U) : L (π u) = g u :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I g kill) u
  refine ⟨AlgEquiv.ofBijective L ⟨?_, ?_⟩⟩
  · intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I y
    change L (π a) = L (π b) at hxy
    rw [hL, hL] at hxy
    apply Ideal.Quotient.eq.mpr
    exact Ideal.mem_span_singleton.mpr ((ker _).mp (by rw [map_sub, hxy, sub_self]))
  · intro y
    obtain ⟨v, hv⟩ := hs y
    refine ⟨π (θ.symm v), (hL _).trans ?_⟩
    change f (θ (θ.symm v)) = y
    rwa [AlgEquiv.apply_symm_apply]

private theorem exchange_pull_principal
    {U V : Type} [CommRing U] [CommRing V] [Algebra ℂ U] [Algebra ℂ V]
    (e : U ≃ₐ[ℂ] V) (w : V) :
    Nonempty ((U ⧸ Ideal.span {e.symm w}) ≃ₐ[ℂ] (V ⧸ Ideal.span {w})) := by
  let I : Ideal V := Ideal.span {w}
  let f : V →ₐ[ℂ] (V ⧸ I) := Ideal.Quotient.mkₐ ℂ I
  have hs : Function.Surjective f := Ideal.Quotient.mkₐ_surjective ℂ I
  have hk (z : V) : f z = 0 ↔ e (e.symm w) ∣ z := by
    rw [AlgEquiv.apply_symm_apply]
    change Ideal.Quotient.mk (Ideal.span {w}) z = 0 ↔ w ∣ z
    exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  exact exchange_quotient_in_chart (U := U) (V := V) (B := V ⧸ I)
    e (e.symm w) f hs hk

set_option maxHeartbeats 3200000 in
theorem exchange_bad_inner_shift_witness {m : ℕ}
    (p q : (MvPolynomial (Fin m) ℂ)[X]) (c : ℂ)
    (hgood : Nonempty
      (((MvPolynomial (Fin m) ℂ)[X] ⧸ Ideal.span {Polynomial.X - Polynomial.aeval q p})
        ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ))
    (hbad : ¬ Nonempty
      (((MvPolynomial (Fin m) ℂ)[X] ⧸ Ideal.span
        {Polynomial.X - Polynomial.aeval (q + Polynomial.C (C c)) p})
        ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ)) :
    let F := (finSuccEquiv ℂ m).symm (Polynomial.X - Polynomial.aeval p q)
    QuotientIsPolynomialRing (m + 1) F ∧ ¬ IsCoordinate (m + 1) F := by
  classical
  let B := MvPolynomial (Fin m) ℂ
  let S := Polynomial B
  let A := MvPolynomial (Fin (m + 1)) ℂ
  let e := finSuccEquiv ℂ m
  let W : S := Polynomial.X - Polynomial.aeval p q
  let F : A := e.symm W
  change QuotientIsPolynomialRing (m + 1) F ∧ ¬ IsCoordinate (m + 1) F
  constructor
  · obtain ⟨j⟩ := hgood
    obtain ⟨swap⟩ := _root_.Problem.Problem.exchange_fixedPoint_quotients p q
    obtain ⟨l⟩ := exchange_pull_principal (finSuccEquiv ℂ m)
      (Polynomial.X - Polynomial.aeval p q)
    change Nonempty ((A ⧸ Ideal.span {F}) ≃ₐ[ℂ] B)
    exact ⟨(l.trans (swap.symm.restrictScalars ℂ)).trans j⟩
  · rintro ⟨φ, i, hi⟩
    let perm := MvPolynomial.renameEquiv ℂ (Equiv.swap i 0)
    have hperm : perm (X i) = X 0 := by
      change rename (Equiv.swap i 0) (X i : A) = _
      rw [rename_X, Equiv.swap_apply_left]
    let θ : S ≃ₐ[ℂ] S := ((e.symm.trans φ.symm).trans perm).trans e
    have hW : θ W = Polynomial.X := by
      change (finSuccEquiv ℂ m) (perm (φ.symm F)) = _
      rw [← hi, AlgEquiv.symm_apply_apply, hperm, finSuccEquiv_X_zero]
    let a : B := C c
    let d : S := Polynomial.C a
    have hd : θ d = d := θ.commutes c
    have hCd : Polynomial.aeval p d = d := (Polynomial.aeval p).commutes a
    have hgen : θ (Polynomial.X - Polynomial.aeval p (q + d)) =
        Polynomial.X - Polynomial.C a := by
      calc
        _ = θ (W - d) := by
          apply congrArg θ
          rw [map_add, hCd]
          dsimp only [W]
          abel
        _ = _ := by rw [map_sub, hW, hd]
    let v : S →ₐ[ℂ] B :=
      Polynomial.eval₂AlgHom (AlgHom.id ℂ B) a (fun _ => Commute.all _ _)
    have hv (s : S) : v s = s.eval a := rfl
    have hsur : Function.Surjective v :=
      fun b => ⟨Polynomial.C b, (hv _).trans Polynomial.eval_C⟩
    obtain ⟨j⟩ := exchange_quotient_in_chart θ
      (Polynomial.X - Polynomial.aeval p (q + d)) v hsur (fun s => by
        rw [hgen, hv]
        exact Polynomial.dvd_iff_isRoot.symm)
    obtain ⟨swap⟩ := _root_.Problem.Problem.exchange_fixedPoint_quotients p (q + d)
    exact hbad ⟨(swap.restrictScalars ℂ).trans j⟩
```
