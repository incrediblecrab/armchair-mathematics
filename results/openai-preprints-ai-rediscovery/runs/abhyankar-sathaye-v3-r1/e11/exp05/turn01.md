```lean
open MvPolynomial
open scoped Polynomial

section SliceResidues

variable {B R : Type*} [CommRing B] [IsDomain B] [CharZero B] [Algebra ℂ B]
  [CommRing R] [Algebra ℂ R]

theorem slice_const_of_derivative (p : B[X]) (h : p.derivative = 0) :
    p = Polynomial.C (p.coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    have he := congrArg (fun q : B[X] => q.coeff n) h
    have hm : p.coeff (n+1) * ((n+1 : ℕ) : B) = 0 := by
      simpa [Polynomial.coeff_derivative, mul_comm] using he
    have hn : ((n+1 : ℕ) : B) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    simpa using (mul_eq_zero.mp hm).resolve_right hn

def sliceResidueIdeal (D : Derivation ℂ R R) (π : R →ₐ[ℂ] B[X])
    (b : B →ₐ[ℂ] R) (hπb : ∀ a, π (b a) = Polynomial.C a)
    (hDb : ∀ a, D (b a) = 0) : Ideal B where
  carrier := {a | ∃ s : R, D (D s) = 0 ∧ π (D s) = Polynomial.C a}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro a d ⟨s, hs, es⟩ ⟨t, ht, et⟩
    exact ⟨s + t, by simp [hs, ht], by simp [es, et]⟩
  smul_mem' := by
    rintro a d ⟨s, hs, es⟩
    have hm (r : R) : D (b a * r) = b a * D r := by
      simp [Derivation.leibniz, hDb, smul_eq_mul]
    exact ⟨b a * s, by simp [hm, hs], by simp [hm, hπb, es, smul_eq_mul]⟩

theorem slice_constant_residue (D : Derivation ℂ R R) (π : R →ₐ[ℂ] B[X])
    {c : B} (hc : c ≠ 0)
    (hred : ∀ s, π (D s) = Polynomial.C c * (π s).derivative)
    (s : R) (hs : π (D s) = 0) : π s = Polynomial.C ((π s).coeff 0) := by
  rw [hred] at hs
  exact slice_const_of_derivative _ ((mul_eq_zero.mp hs).resolve_left
    (Polynomial.C_ne_zero.mpr hc))

variable {ι : Type*}

theorem slice_strip_F (F : MvPolynomial ι ℂ) (hpos : 0 < F.totalDegree)
    (D : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ)) (hDF : D F = 0)
    (π : MvPolynomial ι ℂ →ₐ[ℂ] B[X]) (hker : ∀ r, π r = 0 ↔ F ∣ r)
    (b : B →ₐ[ℂ] MvPolynomial ι ℂ) (hπb : ∀ a, π (b a) = Polynomial.C a)
    (hDb : ∀ a, D (b a) = 0) {c : B} (hc : c ≠ 0)
    (hred : ∀ s, π (D s) = Polynomial.C c * (π s).derivative)
    (s : MvPolynomial ι ℂ) (hs : D (D s) = 0) (hn : D s ≠ 0) :
    ∃ (m : ℕ) (v : MvPolynomial ι ℂ),
      D (D v) = 0 ∧ D s = F^m * D v ∧ π (D v) ≠ 0 := by
  classical
  have hF : F ≠ 0 := by intro e; simp [e] at hpos
  have hm (t : MvPolynomial ι ℂ) : D (F*t) = F * D t := by
    simp [Derivation.leibniz, smul_eq_mul, hDF]
  generalize he : (D s).totalDegree = n
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hz : π (D s) = 0
    · have hdiv : F ∣ s - b ((π s).coeff 0) := by
        apply (hker _).mp
        rw [map_sub, hπb, sub_eq_zero]
        exact slice_constant_residue D π hc hred s hz
      obtain ⟨t, ht⟩ := hdiv
      have hds : D s = F * D t := by
        simpa only [map_sub, hDb, sub_zero, hm] using congrArg D ht
      have hnt : D t ≠ 0 := fun h => hn (by rw [hds, h, mul_zero])
      have htt : D (D t) = 0 := by
        rw [hds, hm] at hs
        exact (mul_eq_zero.mp hs).resolve_left hF
      have hlt : (D t).totalDegree < n := by
        rw [hds, totalDegree_mul_of_isDomain hF hnt] at he
        omega
      obtain ⟨k, v, hv, eqv, hnv⟩ := ih _ hlt t htt hnt rfl
      exact ⟨k+1, v, hv, by rw [hds, eqv, pow_succ', mul_assoc], hnv⟩
    · exact ⟨0, s, hs, by simp, hz⟩

theorem sliceResidueIdeal_ne_bot (F : MvPolynomial ι ℂ) (hpos : 0 < F.totalDegree)
    (D : Derivation ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ)) (hDF : D F = 0)
    (π : MvPolynomial ι ℂ →ₐ[ℂ] B[X]) (hker : ∀ r, π r = 0 ↔ F ∣ r)
    (b : B →ₐ[ℂ] MvPolynomial ι ℂ) (hπb : ∀ a, π (b a) = Polynomial.C a)
    (hDb : ∀ a, D (b a) = 0) {c : B} (hc : c ≠ 0)
    (hred : ∀ s, π (D s) = Polynomial.C c * (π s).derivative)
    (s : MvPolynomial ι ℂ) (hs : D (D s) = 0) (hn : D s ≠ 0) :
    sliceResidueIdeal D π b hπb hDb ≠ ⊥ := by
  obtain ⟨_, v, hv, _, hnv⟩ := slice_strip_F F hpos D hDF π hker b hπb hDb hc hred s hs hn
  have he := slice_constant_residue D π hc hred (D v) (by rw [hv, map_zero])
  have ha : (π (D v)).coeff 0 ∈ sliceResidueIdeal D π b hπb hDb := ⟨v, hv, he⟩
  intro hbot
  rw [hbot, Ideal.mem_bot] at ha
  exact hnv (by rw [he, ha, map_zero])

end SliceResidues
```
