```lean
open scoped Polynomial

section SliceJets

private theorem slice_polynomial_primitive {B : Type*} [CommRing B] [Algebra ℂ B]
    (p : B[X]) : ∃ q : B[X], q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    exact ⟨s + t, by rw [Polynomial.derivative_add, hs, ht]⟩
  | monomial n a =>
    let k : ℂ := ((n + 1 : ℕ) : ℂ)
    have hk : k ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    let d := algebraMap ℂ B k⁻¹
    have hd : d * ((n : B) + 1) = 1 := by
      simpa [d, k] using congrArg (algebraMap ℂ B) (inv_mul_cancel₀ hk)
    refine ⟨Polynomial.monomial (n + 1) (a * d), ?_⟩
    ext j
    by_cases h : j = n
    · subst j
      simp [Polynomial.coeff_derivative, Polynomial.coeff_monomial] <;>
        linear_combination a * hd
    · simp [Polynomial.coeff_derivative, Polynomial.coeff_monomial, h, Ne.symm h]

theorem slice_second_all_jets {R B : Type*} [CommRing R] [Algebra ℂ R]
    [CommRing B] [Algebra ℂ B] (D : Derivation ℂ R R) (F : R) (hDF : D F = 0)
    (π : R →ₐ[ℂ] B[X]) (hsur : Function.Surjective π)
    (hker : ∀ r, π r = 0 ↔ F ∣ r) {c : B} (hc : IsUnit c)
    (hred : ∀ r, π (D r) = Polynomial.C c * (π r).derivative)
    (n : ℕ) (r : R) : ∃ s w : R, r = D (D s) + F^n * w := by
  have hit (p : B[X]) : ∃ t : B[X], Polynomial.C c * t.derivative = p := by
    obtain ⟨u, hu⟩ := hc
    obtain ⟨t, ht⟩ := slice_polynomial_primitive (Polynomial.C (↑u⁻¹ : B) * p)
    refine ⟨t, ?_⟩
    rw [ht, ← hu, ← mul_assoc, ← map_mul] <;> simp
  have step (x : R) : ∃ s w : R, x = D (D s) + F*w := by
    obtain ⟨y, hy⟩ := hit (π x)
    obtain ⟨z, hz⟩ := hit y
    obtain ⟨s, hs⟩ := hsur z
    have h₁ : π (D s) = y := by rw [hred s, hs, hz]
    have h₂ : π (D (D s)) = π x := by rw [hred (D s), h₁, hy]
    obtain ⟨w, hw⟩ := (hker (x - D (D s))).mp (by rw [map_sub, h₂, sub_self])
    exact ⟨s, w, by linear_combination hw⟩
  have pull (t : R) : D (F*t) = F * D t := by
    simp [Derivation.leibniz, hDF, smul_eq_mul]
  induction n generalizing r with
  | zero => exact ⟨0, r, by simp⟩
  | succ n ih =>
    obtain ⟨s, x, hx⟩ := step r
    obtain ⟨t, w, hw⟩ := ih x
    refine ⟨s + F*t, w, ?_⟩
    simp only [map_add, pull, pow_succ']
    linear_combination hx + F * hw

theorem slice_failure_unbounded_torsion {R B : Type*} [CommRing R] [Algebra ℂ R]
    [CommRing B] [Algebra ℂ B] (D : Derivation ℂ R R) (F : R) (hDF : D F = 0)
    (π : R →ₐ[ℂ] B[X]) (hsur : Function.Surjective π)
    (hker : ∀ r, π r = 0 ↔ F ∣ r) {c : B} (hc : IsUnit c)
    (hred : ∀ r, π (D r) = Polynomial.C c * (π r).derivative)
    (hbad : ¬ ∃ s : R, D (D s) = 0 ∧ π s = Polynomial.X) (n : ℕ) :
    ∃ z : R, (∃ t : R, D (D t) = F^(n+1) * z) ∧
      ¬ ∃ t : R, D (D t) = F^n * z := by
  obtain ⟨v, hv⟩ := hsur Polynomial.X
  have h₁ : π (D v) = Polynomial.C c := by rw [hred v, hv]; simp
  have h₂ : π (D (D v)) = 0 := by rw [hred (D v), h₁]; simp
  obtain ⟨e, he⟩ := (hker _).mp h₂
  obtain ⟨w, z, hw⟩ := slice_second_all_jets D F hDF π hsur hker hc hred n e
  have pull (x : R) : D (F*x) = F * D x := by
    simp [Derivation.leibniz, hDF, smul_eq_mul]
  refine ⟨z, ⟨v - F*w, ?_⟩, ?_⟩
  · simp only [map_sub, pull, he, pow_succ']
    linear_combination F * hw
  · rintro ⟨t, ht⟩
    apply hbad
    refine ⟨v - F*(w+t), ?_, ?_⟩
    · simp only [map_sub, map_add, pull, he, ht]
      linear_combination F * hw
    · rw [map_sub, map_mul, (hker F).mpr dvd_rfl, zero_mul, sub_zero, hv]

end SliceJets
```
