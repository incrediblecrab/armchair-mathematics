```lean
open scoped Polynomial
open Polynomial

theorem modification_base_injective {A : Type*} [CommRing A] [IsDomain A]
    {a : A} (ha : a ≠ 0) (b : A) :
    Function.Injective ((Ideal.Quotient.mk (Ideal.span {C a * X - C b})).comp
      (C : A →+* A[X])) := by
  intro x y heq
  have hd : C a * X - C b ∣ C (x - y) := by
    rw [map_sub]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heq)
  by_contra hn
  have hne : (C (x - y) : A[X]) ≠ 0 := C_ne_zero.mpr (sub_ne_zero.mpr hn)
  have hlo := Polynomial.natDegree_le_of_dvd hd hne
  rw [natDegree_C] at hlo
  have hone : (C a * (X : A[X])).natDegree = 1 := by
    rw [natDegree_mul (C_ne_zero.mpr ha) X_ne_zero]
    simp
  have hhi := Polynomial.natDegree_add_le (C a * X - C b) (C b)
  rw [sub_add_cancel, hone, natDegree_C, Nat.max_zero] at hhi
  omega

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
  have hUa : U (C a) = 0 := by
    obtain ⟨t, ht⟩ := hd
    rw [ht, map_mul, map_mul, hUd, zero_mul]
  have hqF : q F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hUF : U (C a * X - C b) = 0 := by
    change Q (q F) = 0
    rw [hqF, map_zero]
  have hUb : U (C b) = 0 := by
    simpa only [map_sub, map_mul, hUa, zero_mul, zero_sub, neg_eq_zero] using hUF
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
  have hwC (x : A) : w (C (π x)) = U (C x) := by
    change Polynomial.eval₂ cj (U X) (C (π x)) = _
    rw [Polynomial.eval₂_C] <;> rfl
  have hwX : w X = U X := by
    change Polynomial.eval₂ cj (U X) X = _
    rw [Polynomial.eval₂_X]
  have hback (p : A[X]) : w (p.map π) = U p := by
    induction p using Polynomial.induction_on' with
    | add p t hp ht => simp only [Polynomial.map_add, map_add, hp, ht]
    | monomial n x =>
      rw [← C_mul_X_pow_eq_monomial]
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        map_mul, map_pow, hwC, hwX]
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
```
