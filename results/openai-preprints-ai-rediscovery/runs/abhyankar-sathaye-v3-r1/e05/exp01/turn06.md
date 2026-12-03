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
    obtain ⟨b, hb⟩ := (hu.dvd : (↑(n+1 : ℕ) : S) ∣ a)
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
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    have ha : D (a : A) = 0 := a.property
    simp only [Polynomial.derivative_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      map_mul, map_pow, sliceEval_C, sliceEval_X, D.leibniz, D.leibniz_pow, ha, hF,
      smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring

theorem sliceEval_bijective [IsDomain A] [CharZero A] (D : Derivation ℂ A A) {F : A}
    (hF : D F = 1) (hD : ∀ a, ∃ k : ℕ, D^[k] a = 0) :
    Function.Bijective (sliceEval D F) := by
  let E := sliceEval D F
  have compat := sliceEval_deriv D hF
  have hz : ∀ (k : ℕ) (p : Polynomial (sliceConstants D)), p.natDegree = k →
      E p = 0 → p = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hk hp
      have hd : p.derivative = 0 := by
        by_cases hk' : p.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hk', Polynomial.derivative_C]
        apply ih _ (show p.derivative.natDegree < k by
          rw [← hk]; exact Polynomial.natDegree_derivative_lt hk') _ rfl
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
      simpa only [E, sliceEval_C] using sub_add_cancel a (E q)
  constructor
  · intro p q hpq
    apply sub_eq_zero.mp
    apply hz _ _ rfl
    rw [map_sub, hpq, sub_self]
  · intro a
    obtain ⟨k, hk⟩ := hD a
    exact hs k a hk

noncomputable def sliceQuotientConstants [IsDomain A] [CharZero A]
    (D : Derivation ℂ A A) {F : A} (hF : D F = 1)
    (hD : ∀ a, ∃ k : ℕ, D^[k] a = 0) : (A ⧸ Ideal.span {F}) ≃ₐ[ℂ] sliceConstants D := by
  let E := AlgEquiv.ofBijective (sliceEval D F) (sliceEval_bijective D hF hD)
  let I : Ideal (Polynomial (sliceConstants D)) := Ideal.span {Polynomial.X - Polynomial.C 0}
  have heX : E Polynomial.X = F := sliceEval_X D F
  refine (Ideal.quotientEquivAlg I (Ideal.span {F}) E ?_).symm.trans
    ((Polynomial.quotientSpanXSubCAlgEquiv (0 : sliceConstants D)).restrictScalars ℂ)
  simp [I, Ideal.map_span, heX]

open MvPolynomial in
theorem isCoordinate_of_slice {m : ℕ} {F : MvPolynomial (Fin (m+1)) ℂ}
    (hQ : QuotientIsPolynomialRing (m+1) F)
    (D : Derivation ℂ (MvPolynomial (Fin (m+1)) ℂ) (MvPolynomial (Fin (m+1)) ℂ))
    (hD : ∀ a, ∃ k : ℕ, D^[k] a = 0) (hF : D F = 1) : IsCoordinate (m+1) F := by
  obtain ⟨e⟩ := hQ
  let L : sliceConstants D ≃ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    (sliceQuotientConstants D hF hD).symm.trans e
  let E := AlgEquiv.ofBijective (sliceEval D F) (sliceEval_bijective D hF hD)
  refine ⟨(finSuccEquiv ℂ m).trans ((Polynomial.mapAlgEquiv L.symm).trans E), 0, ?_⟩
  change E ((Polynomial.mapAlgEquiv L.symm) (finSuccEquiv ℂ m (X 0))) = F
  have hm : Polynomial.mapAlgEquiv L.symm Polynomial.X = Polynomial.X := Polynomial.map_X _
  rw [finSuccEquiv_X_zero, hm]
  exact sliceEval_X D F
end Slice
```
