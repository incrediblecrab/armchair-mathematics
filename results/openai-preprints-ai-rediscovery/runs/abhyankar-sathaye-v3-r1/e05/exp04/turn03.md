```lean
open MvPolynomial

def cyclicDiff {A : Type*} [CommRing A] [Algebra ℂ A] (s : A →ₐ[ℂ] A) : Ideal A :=
  Ideal.span (Set.range fun a => s a - a)

theorem cyclicDiff_presentation {A ι : Type*} [CommRing A] [Algebra ℂ A]
    (s : A →ₐ[ℂ] A) (q : MvPolynomial ι ℂ →ₐ[ℂ] A) (hq : Function.Surjective q) :
    cyclicDiff s = Ideal.span (Set.range fun i => s (q (X i)) - q (X i)) := by
  let J : Ideal A := Ideal.span (Set.range fun i => s (q (X i)) - q (X i))
  let p := Ideal.Quotient.mkₐ ℂ J
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    obtain ⟨f, rfl⟩ := hq a
    have h : (p.comp s).comp q = p.comp q := by
      apply MvPolynomial.algHom_ext
      intro i
      exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)
    exact Ideal.Quotient.eq.mp (DFunLike.congr_fun h f : p (s (q f)) = p (q f))
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨q (X i), rfl⟩

theorem cyclicDiff_diagonal {A ι : Type*} [CommRing A] [Algebra ℂ A]
    (s : A →ₐ[ℂ] A) (q : MvPolynomial ι ℂ →ₐ[ℂ] A) (hq : Function.Surjective q)
    (w : ι → ℂ) (he : ∀ i, s (q (X i)) = algebraMap ℂ A (w i) * q (X i)) :
    cyclicDiff s = Ideal.span ((fun i => q (X i)) '' {i | w i ≠ 1}) := by
  rw [cyclicDiff_presentation s q hq]
  have hd i : s (q (X i)) - q (X i) = algebraMap ℂ A (w i - 1) * q (X i) := by
    rw [he, map_sub, map_one, sub_mul, one_mul]
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨i, rfl⟩
    change s (q (X i)) - q (X i) ∈ Ideal.span _
    rw [hd i]
    by_cases hi : w i = 1
    · simp [hi]
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩
    change w i ≠ 1 at hi
    have hm : s (q (X i)) - q (X i) ∈
        Ideal.span (Set.range fun j => s (q (X j)) - q (X j)) :=
      Ideal.subset_span ⟨i, rfl⟩
    rw [hd] at hm
    have H := Ideal.mul_mem_left _ (algebraMap ℂ A ((w i - 1)⁻¹)) hm
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hi), map_one, one_mul] at H

theorem movedIdeal_prime {ι : Type*} (S : Set ι) :
    (Ideal.span ((X (R := ℂ)) '' S)).IsPrime := by
  classical
  let J := Ideal.span ((X (R := ℂ)) '' S)
  let r : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
    aeval (fun i => if i ∈ S then 0 else X i)
  let p := Ideal.Quotient.mkₐ ℂ J
  have hr i : r (X i) = if i ∈ S then 0 else X i := aeval_X _ _
  have hpr : p.comp r = p := by
    apply MvPolynomial.algHom_ext
    intro i
    change p (r (X i)) = p (X i)
    rw [hr]
    by_cases hi : i ∈ S
    · rw [if_pos hi, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, hi, rfl⟩)).symm
    · rw [if_neg hi]
  have hJ : J = RingHom.ker r := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      change r (X i) = 0
      rw [hr, if_pos hi]
    · intro a ha
      change r a = 0 at ha
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change p a = 0
      have hh : p (r a) = p a := DFunLike.congr_fun hpr a
      rw [← hh, ha, map_zero]
  change J.IsPrime
  rw [hJ]
  exact RingHom.ker_isPrime r

theorem scalar_X_of_principal_moved {ι : Type*} (S : Set ι) (u : MvPolynomial ι ℂ)
    (hp : Ideal.span {u} = Ideal.span (X '' S)) (hne : u ≠ 0) (hnu : ¬ IsUnit u) :
    ∃ i ∈ S, ∃ c : ℂ, c ≠ 0 ∧ C c * X i = u := by
  classical
  by_cases hs : S.Nonempty
  · obtain ⟨i, hi⟩ := hs
    have hm : X i ∈ Ideal.span {u} := hp ▸ Ideal.subset_span ⟨i, hi, rfl⟩
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hm
    have hbu := ((prime_X (R := ℂ) (i := i)).irreducible.isUnit_or_isUnit hb).resolve_left hnu
    obtain ⟨hc, hd⟩ := isUnit_iff_totalDegree_of_isReduced.mp hbu
    let c := b.coeff 0
    have hbc : b = C c := totalDegree_eq_zero_iff_eq_C.mp hd
    have hc' : c ≠ 0 := isUnit_iff_ne_zero.mp hc
    refine ⟨i, hi, c⁻¹, inv_ne_zero hc', ?_⟩
    rw [hb, hbc, mul_left_comm, ← map_mul, inv_mul_cancel₀ hc', map_one, mul_one]
  · have hm : u ∈ Ideal.span {u} := Ideal.subset_span (Set.mem_singleton u)
    rw [hp, Set.not_nonempty_iff_eq_empty.mp hs, Set.image_empty, Ideal.span_empty,
      Ideal.mem_bot] at hm
    exact (hne hm).elim

theorem scaled_X_coordinate {m : ℕ} (i : Fin m) {c : ℂ} (hc : c ≠ 0) :
    IsCoordinate m (C c * X i) := by
  let d (a : ℂ) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    aeval (fun j => C a * X j)
  have hd a b (hab : b * a = 1) : (d a).comp (d b) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [d, ← mul_assoc, ← map_mul, hab]
  exact ⟨AlgEquiv.ofAlgHom (d c) (d c⁻¹) (hd _ _ (inv_mul_cancel₀ hc))
    (hd _ _ (mul_inv_cancel₀ hc)), i, aeval_X _ _⟩

#check Ideal.comap_map_of_surjective
#check Ideal.map_span
#check Ideal.map_sup
#check Ideal.map_le_iff_le_comap
#check Ideal.Quotient.liftₐ_comp
#check Polynomial.aeval_X
#check Polynomial.algHom_ext
```
