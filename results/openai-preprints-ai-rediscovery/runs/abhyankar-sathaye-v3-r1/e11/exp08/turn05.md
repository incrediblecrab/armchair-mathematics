```lean
open scoped Polynomial
open MvPolynomial

theorem deck_power_chart_generates (q : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] (ℂ[X])[X])
    (hq : Function.Surjective q) (m : ℕ)
    (hs : q (X 0) = Polynomial.C (Polynomial.X : ℂ[X]))
    (ht : q (X 1) = Polynomial.X ^ m) :
    Algebra.adjoin ℂ[X] ({q (X 2), Polynomial.X ^ m} : Set ((ℂ[X])[X])) = ⊤ := by
  let S := Algebra.adjoin ℂ[X] ({q (X 2), Polynomial.X ^ m} : Set ((ℂ[X])[X]))
  have hX (i : Fin 3) : q (X i) ∈ S := by
    fin_cases i
    · change q (X 0) ∈ S
      rw [hs]
      exact S.algebraMap_mem _
    · change q (X 1) ∈ S
      rw [ht]
      exact Algebra.subset_adjoin (by simp)
    · change q (X 2) ∈ S
      exact Algebra.subset_adjoin (by simp)
  have hall (p : MvPolynomial (Fin 3) ℂ) : q p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [show q (C a) = Polynomial.C (Polynomial.C a) from q.commutes a]
      exact S.algebraMap_mem _
    | add p r hp hr => rw [map_add]; exact S.add_mem hp hr
    | mul_X p i hp => rw [map_mul]; exact S.mul_mem hp (hX i)
  apply top_unique
  intro v _
  obtain ⟨p, rfl⟩ := hq v
  exact hall p

theorem deck_difference_principal {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (g : A →ₐ[k] A) (W : Set A) (h : A)
    (hfix : ∀ a ∈ W, g a = a) (hgen : Algebra.adjoin k (insert h W) = ⊤) :
    Ideal.span (Set.range fun a => g a - a) = Ideal.span {g h - h} := by
  let I := Ideal.span {g h - h}
  let q := Ideal.Quotient.mkₐ k I
  have eqmod (a : A) (ha : a ∈ Algebra.adjoin k (insert h W)) : q (g a) = q a := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
      · rw [hfix a ha]
    | algebraMap c => rw [g.commutes]
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | mul a b _ _ ha hb => simp only [map_mul, ha, hb]
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨a, rfl⟩
    exact Ideal.Quotient.eq.mp (eqmod a (by rw [hgen]; trivial))
  · rintro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact Ideal.subset_span ⟨h, rfl⟩

theorem deck_principal_axes {ι : Type*} (T : Set ι) (u : MvPolynomial ι ℂ)
    (hp : Ideal.span {u} = Ideal.span (X '' T)) : T.Subsingleton := by
  classical
  have hdiv {i : ι} (hi : i ∈ T) : u ∣ X i :=
    Ideal.mem_span_singleton.mp (hp ▸ Ideal.subset_span ⟨i, hi, rfl⟩)
  let ε := MvPolynomial.eval (fun _ : ι => (0 : ℂ))
  have hk : Ideal.span {u} ≤ RingHom.ker ε := by
    rw [hp]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, _, rfl⟩
    exact MvPolynomial.eval_X i
  have hzero : ε u = 0 := hk (Ideal.subset_span (Set.mem_singleton u))
  have hnu : ¬ IsUnit u := by
    intro hu
    exact not_isUnit_zero (hzero ▸ hu.map ε)
  intro i hi j hj
  by_contra hne
  obtain ⟨b, hb⟩ := hdiv hi
  obtain ⟨d, hd⟩ := hdiv hj
  have hub := ((prime_X (R := ℂ) (i := i)).irreducible.isUnit_or_isUnit hb).resolve_left hnu
  let v := MvPolynomial.eval (fun l : ι => if l = i then (0 : ℂ) else 1)
  have vi : v (X i) = 0 := by simp [v]
  have vj : v (X j) = 1 := by simp [v, Ne.symm hne]
  have hi' := congrArg v hb
  rw [vi, map_mul] at hi'
  have hu0 := (mul_eq_zero.mp hi'.symm).resolve_right (hub.map v).ne_zero
  have hj' := congrArg v hd
  rw [vj, map_mul, hu0, zero_mul] at hj'
  exact one_ne_zero hj'

theorem deck_monogenic_eigenchart {ι A : Type*} [CommRing A] [Algebra ℂ A]
    (g : A →ₐ[ℂ] A) (W : Set A) (h : A)
    (hfix : ∀ a ∈ W, g a = a) (hgen : Algebra.adjoin ℂ (insert h W) = ⊤)
    (e : MvPolynomial ι ℂ ≃ₐ[ℂ] A) (w : ι → ℂ)
    (hw : ∀ i, g (e (X i)) = algebraMap ℂ A (w i) * e (X i)) :
    ({i | w i ≠ 1} : Set ι).Subsingleton := by
  have he : Ideal.span {g h - h} = Ideal.span ((fun i => e (X i)) '' {i | w i ≠ 1}) :=
    (deck_difference_principal g W h hfix hgen).symm.trans
      (Problem.cyclicDiff_diagonal g e.toAlgHom e.surjective w hw)
  apply deck_principal_axes _ (e.symm (g h - h))
  have hm := congrArg (Ideal.map e.symm.toAlgHom.toRingHom) he
  simpa only [Ideal.map_span, Set.image_singleton, Set.image_image,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgEquiv.coe_algHom,
    AlgEquiv.symm_apply_apply] using hm
```
