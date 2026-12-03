```lean
section Slice
variable {A : Type*} [CommRing A] [Algebra ℂ A]

def sliceConstants (D : Derivation ℂ A A) : Subalgebra ℂ A where
  carrier := {a | D a = 0}
  add_mem' := by intro a b ha hb; exact (map_add D a b).trans (by rw [ha, hb, add_zero])
  mul_mem' := by intro a b ha hb; exact (D.leibniz a b).trans (by rw [ha, hb]; simp)
  algebraMap_mem' := D.map_algebraMap

theorem slicePrimitive (S : Type*) [CommRing S] [Algebra ℂ S] (p : Polynomial S) :
    ∃ q : Polynomial S, q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f, rfl⟩ := hp
    obtain ⟨g, rfl⟩ := hq
    exact ⟨f+g, Polynomial.derivative_add⟩
  | monomial n a =>
    have hn : (↑(n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hu : IsUnit (↑(n+1 : ℕ) : S) := by
      simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ S)
    obtain ⟨b, hb⟩ := hu.dvd a
    refine ⟨Polynomial.monomial (n+1) b, ?_⟩
    simp [Polynomial.derivative_monomial, hb, mul_comm]

noncomputable def sliceEval (D : Derivation ℂ A A) (F : A) :
    Polynomial (sliceConstants D) →ₐ[ℂ] A :=
  (Polynomial.aeval (R := ↥(sliceConstants D)) F).restrictScalars ℂ

@[simp] theorem sliceEval_C (D : Derivation ℂ A A) (F : A) (a : sliceConstants D) :
    sliceEval D F (Polynomial.C a) = (a : A) :=
  Polynomial.aeval_C _ _

@[simp] theorem sliceEval_X (D : Derivation ℂ A A) (F : A) :
    sliceEval D F Polynomial.X = F :=
  Polynomial.aeval_X _

theorem sliceEval_deriv (D : Derivation ℂ A A) {F : A} (hF : D F = 1)
    (p : Polynomial (sliceConstants D)) :
    D (sliceEval D F p) = sliceEval D F p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, Polynomial.derivative_add, hp, hq]
  | monomial n a =>
    have ha : D (a : A) = 0 := a.property
    simp [Polynomial.derivative_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      D.leibniz, D.leibniz_pow, ha, hF, smul_eq_mul, nsmul_eq_mul, mul_assoc,
      mul_comm, mul_left_comm]

theorem sliceEval_bijective [IsDomain A] [CharZero A] (D : Derivation ℂ A A) {F : A}
    (hF : D F = 1) (hD : ∀ a, ∃ k : ℕ, D^[k] a = 0) :
    Function.Bijective (sliceEval D F) := by
  let E := sliceEval D F
  have compat := sliceEval_deriv D hF
  have hz : ∀ (k : ℕ) (p : Polynomial (sliceConstants D)), p.natDegree = k →
      E p = 0 → p = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p hk hp
      have hd : p.derivative = 0 := by
        by_cases hk' : p.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hk', Polynomial.derivative_C]
        apply ih _ (hk ▸ Polynomial.natDegree_derivative_lt hk') _ rfl
        change sliceEval D F p.derivative = 0
        rw [← compat, show sliceEval D F p = 0 from hp, map_zero]
      have hC := Polynomial.eq_C_of_derivative_eq_zero hd
      rw [hC] at hp ⊢
      have hc : p.coeff 0 = 0 := Subtype.ext (by simpa [E] using hp)
      rw [hc, map_zero]
  have hs : ∀ (k : ℕ) (a : A), D^[k] a = 0 → ∃ p, E p = a := by
    intro k
    induction k with
    | zero =>
      intro a ha
      exact ⟨0, E.map_zero.trans ha.symm⟩
    | succ k ih =>
      intro a ha
      obtain ⟨p, hp⟩ := ih (D a) (by simpa only [Function.iterate_succ_apply] using ha)
      obtain ⟨q, hq⟩ := slicePrimitive _ p
      have hker : D (a - E q) = 0 := by
        rw [map_sub, show D (E q) = E q.derivative from compat q, hq, hp, sub_self]
      refine ⟨Polynomial.C (⟨a - E q, hker⟩ : sliceConstants D) + q, ?_⟩
      rw [map_add]
      exact sub_add_cancel _ _
  constructor
  · intro p q hpq
    apply sub_eq_zero.mp
    apply hz _ _ rfl
    rw [map_sub, hpq, sub_self]
  · intro a
    obtain ⟨k, hk⟩ := hD a
    exact hs k a hk
end Slice

#check Polynomial.quotientSpanXEquiv
#check Polynomial.quotientSpanXSubCAlgEquiv
#check Ideal.quotientEquivAlg
#check Ideal.quotientEquivAlgOfEq
#check Ideal.map_span
#check Polynomial.X_dvd_iff
#check Polynomial.aeval_C
#check Derivation.smul_apply
```
