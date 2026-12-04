```lean
open scoped Polynomial
open Polynomial

private theorem modification_poly_ext {A B : Type*} [CommRing A] [CommRing B]
    (s t : A[X] →+* B) (hc : ∀ a, s (C a) = t (C a)) (hx : s X = t X) :
    s = t := by
  apply RingHom.ext
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, hc, hx]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
theorem modification_residue_equiv {A : Type*} [CommRing A]
    (a b d : A) (hd : d ∣ a) :
    let I : Ideal A[X] := Ideal.span {C a * X - C b}
    let q := Ideal.Quotient.mk I
    let J : Ideal A := Ideal.span ({d, b} : Set A)
    ∃ e : ((A[X] ⧸ I) ⧸ Ideal.span {q (C d)}) ≃+* (A ⧸ J)[X],
      ∀ p : A[X], e (Ideal.Quotient.mk _ (q p)) = p.map (Ideal.Quotient.mk J) := by
  let F : A[X] := C a * X - C b
  let I : Ideal A[X] := Ideal.span {F}
  let q := Ideal.Quotient.mk I
  let J : Ideal A := Ideal.span ({d, b} : Set A)
  let π := Ideal.Quotient.mk J
  let H : Ideal (A[X] ⧸ I) := Ideal.span {q (C d)}
  let Q := Ideal.Quotient.mk H
  let U := Q.comp q
  change ∃ e : ((A[X] ⧸ I) ⧸ H) ≃+* (A ⧸ J)[X], ∀ p : A[X], e (U p) = p.map π
  have hπd : π d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hπb : π b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hπa : π a = 0 := by
    obtain ⟨t, ht⟩ := hd
    rw [ht, map_mul, hπd, zero_mul]
  let red := Polynomial.mapRingHom π
  have hred : red F = 0 := by
    change (C a * X - C b).map π = 0
    simp [hπa, hπb]
  have killI (p : A[X]) (hp : p ∈ I) : red p = 0 := by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hp
    rw [ht, map_mul, hred, zero_mul]
  let v := Ideal.Quotient.lift I red killI
  have hv (p : A[X]) : v (q p) = red p := rfl
  have hvd : v (q (C d)) = 0 := by
    rw [hv]
    change (C d).map π = 0
    simp [hπd]
  have killH (s : A[X] ⧸ I) (hs : s ∈ H) : v s = 0 := by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hs
    rw [ht, map_mul, hvd, zero_mul]
  let f := Ideal.Quotient.lift H v killH
  have hf (p : A[X]) : f (U p) = p.map π := rfl
  have hUd : U (C d) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hqrel : q (C a * X) = q (C b) :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton F))
  have hUb : U (C b) = 0 := by
    change Q (q (C b)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.mem_span_singleton.mpr
    obtain ⟨t, ht⟩ := hd
    refine ⟨q (C t * X), ?_⟩
    calc
      q (C b) = q (C a * X) := hqrel.symm
      _ = q (C d * (C t * X)) := by rw [ht, map_mul C, mul_assoc]
      _ = q (C d) * q (C t * X) := map_mul q _ _
  let c := U.comp (C : A →+* A[X])
  have hJ : J ≤ RingHom.ker c := by
    apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · subst x
      exact hUd
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact hUb
  let cj := Ideal.Quotient.lift J c (fun x hx => hJ hx)
  let w := Polynomial.eval₂RingHom cj (U X)
  have hwu : w.comp red = U := by
    apply modification_poly_ext
    · intro x
      change Polynomial.eval₂ cj (U X) ((C x).map π) = U (C x)
      rw [Polynomial.map_C, Polynomial.eval₂_C]
      rfl
    · change Polynomial.eval₂ cj (U X) (X.map π) = U X
      rw [Polynomial.map_X, Polynomial.eval₂_X]
  have hback (p : A[X]) : w (p.map π) = U p := DFunLike.congr_fun hwu p
  have hsU : Function.Surjective U := by
    intro y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact ⟨p, rfl⟩
  have hinj : Function.Injective f := by
    intro x y h
    obtain ⟨p, rfl⟩ := hsU x
    obtain ⟨t, rfl⟩ := hsU y
    rw [hf, hf] at h
    exact (hback p).symm.trans ((congrArg w h).trans (hback t))
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨p, hp⟩ := Polynomial.map_surjective π Ideal.Quotient.mk_surjective y
    exact ⟨U p, (hf p).trans hp⟩
  exact ⟨RingEquiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

theorem modification_prime_residue_iff {A : Type*} [CommRing A]
    (a b d : A) (hd : d ∣ a) :
    let I : Ideal A[X] := Ideal.span {C a * X - C b}
    (Ideal.span {Ideal.Quotient.mk I (C d)}).IsPrime ↔
      (Ideal.span ({d, b} : Set A)).IsPrime := by
  let I : Ideal A[X] := Ideal.span {C a * X - C b}
  let H : Ideal (A[X] ⧸ I) := Ideal.span {Ideal.Quotient.mk I (C d)}
  let J : Ideal A := Ideal.span ({d, b} : Set A)
  change H.IsPrime ↔ J.IsPrime
  obtain ⟨e, _⟩ := modification_residue_equiv a b d hd
  change ((A[X] ⧸ I) ⧸ H) ≃+* (A ⧸ J)[X] at e
  constructor
  · intro h
    letI : H.IsPrime := h
    letI : IsDomain (A ⧸ J)[X] := Function.Injective.isDomain e.symm e.symm.injective
    exact (Ideal.Quotient.isDomain_iff_prime J).mp
      (Function.Injective.isDomain (C : A ⧸ J →+* (A ⧸ J)[X]) C_injective)
  · intro h
    letI : J.IsPrime := h
    exact (Ideal.Quotient.isDomain_iff_prime H).mp (Function.Injective.isDomain e e.injective)

theorem modification_reflect_unit {A ι : Type*} [CommRing A] [Algebra ℂ A]
    (j : A →ₐ[ℂ] MvPolynomial ι ℂ) (hj : Function.Injective j) (a : A) :
    IsUnit (j a) ↔ IsUnit a := by
  refine ⟨fun h => ?_, fun h => h.map j⟩
  obtain ⟨hu, hd⟩ := MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp h
  let t : ℂ := (j a).coeff 0
  have he : j a = MvPolynomial.C t := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
  have ha : a = algebraMap ℂ A t := hj (he.trans (j.commutes t).symm)
  exact ha ▸ hu.map (algebraMap ℂ A)
```
