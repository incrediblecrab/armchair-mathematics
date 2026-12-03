```lean
theorem pack_moment (K : Type) [Field K] [Fintype K] (i : ℕ)
    (hi : i < Fintype.card K) :
    (∑ t : K, t ^ i) = if i = Fintype.card K - 1 then -1 else 0 := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  let e : Kˣ ≃ {t : K // t ≠ 0} :=
    { toFun := fun u => ⟨u, u.ne_zero⟩
      invFun := fun t => Units.mk0 t.val t.property
      left_inv := fun _ => Units.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun t : K => t ^ i) 0,
    ← e.sum_comp (fun t : {x : K // x ≠ 0} => t.val ^ i)]
  change (0 : K) ^ i + (∑ u : Kˣ, (u : K) ^ i) = _
  rw [FiniteField.sum_pow_units]
  cases i with
  | zero =>
    have h : 0 ≠ Fintype.card K - 1 := by omega
    simp [h]
  | succ j =>
    have he : (Fintype.card K - 1 ∣ j + 1) ↔ j + 1 = Fintype.card K - 1 := by
      constructor
      · intro hd
        have := Nat.le_of_dvd (Nat.succ_pos j) hd
        omega
      · intro h
        rw [h]
    simp [he]

theorem pack_sum_reduced (K : Type) [Field K] [Fintype K]
    {A : Type} [CommRing A] [Algebra K A] (p : Polynomial A)
    (hp : p.natDegree < Fintype.card K) :
    (∑ t : K, p.eval (algebraMap K A t)) = -p.coeff (Fintype.card K - 1) := by
  classical
  change (∑ t : K, Polynomial.eval₂ (RingHom.id A) (algebraMap K A t) p) = _
  simp only [Polynomial.eval₂_eq_sum_range, RingHom.id_apply]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i ∈ Finset.range (p.natDegree + 1),
          if i = Fintype.card K - 1 then -(p.coeff i) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [← Finset.mul_sum]
      simp only [← map_pow, ← map_sum]
      rw [pack_moment K i (by omega)]
      split <;> simp
    _ = _ := by
      rw [Finset.sum_ite_eq']
      split
      · rfl
      · rename_i h
        simp only [Finset.mem_range, not_lt] at h
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), neg_zero]

theorem pack_sum_remainder (K : Type) [Field K] [Fintype K]
    {A : Type} [CommRing A] [Nontrivial A] [Algebra K A] (p : Polynomial A) :
    (∑ t : K, p.eval (algebraMap K A t)) =
      -(p.modByMonic (Polynomial.X ^ Fintype.card K - Polynomial.X)).coeff
        (Fintype.card K - 1) := by
  classical
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  let Q : Polynomial A := Polynomial.X ^ Fintype.card K - Polynomial.X
  have hm : Q.Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]
    exact_mod_cast hq
  have hd : Q.natDegree = Fintype.card K := Polynomial.natDegree_X_pow_sub_X hq
  have hn : Q ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hd
    omega
  have hr := Polynomial.natDegree_modByMonic_lt p hm hn
  rw [hd] at hr
  calc
    _ = ∑ t : K, (p.modByMonic Q).eval (algebraMap K A t) := by
      apply Finset.sum_congr rfl
      intro t _
      have ht : Q.eval (algebraMap K A t) = 0 := by
        simp [Q, ← map_pow, FiniteField.pow_card]
      have h := congrArg (Polynomial.eval (algebraMap K A t))
        (Polynomial.modByMonic_add_div p Q)
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, ht, zero_mul, add_zero] using h.symm
    _ = _ := pack_sum_reduced K _ hr

#check Module.Basis.traceDual_repr
#check Module.Basis.traceDual_apply
#check Module.Basis.trace_traceDual_mul
#check Algebra.trace_eq_sum_embeddings
#check Algebra.trace_eq_sum_automorphisms_apply
#check FiniteField.trace_eq_sum_frobenius
#check FiniteField.frobeniusAlgEquiv
#check FiniteField.bijective_frobeniusAlgEquiv
#check Polynomial.eval₂AlgHom
#check Polynomial.aeval_def
#check MvPolynomial.algHom_ext
#check Module.Basis.equivFun
#check ZMod.finEquiv
#check Fintype.card_congr
#check Module.card_fintype
#check GaloisField
#check GaloisField.card
#check GaloisField.finrank
```
