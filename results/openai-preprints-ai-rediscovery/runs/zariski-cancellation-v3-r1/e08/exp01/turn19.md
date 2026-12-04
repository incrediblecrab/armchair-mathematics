```lean
namespace PlaneReflection

noncomputable section

abbrev K := Polynomial ℂ
abbrev Plane := MvPolynomial Bool ℂ

private theorem diff_dvd {R S ι : Type} [CommRing R] [CommRing S] [Algebra R S]
    (F G : MvPolynomial ι R →ₐ[R] S) (d : S)
    (h : ∀ i, d ∣ F (MvPolynomial.X i) - G (MvPolynomial.X i)) (p : MvPolynomial ι R) :
    d ∣ F p - G p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hf : F (MvPolynomial.C c) = algebraMap R S c := F.commutes c
    have hg : G (MvPolynomial.C c) = algebraMap R S c := G.commutes c
    rw [hf, hg, sub_self]
    exact dvd_zero _
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    refine ⟨u + v, ?_⟩
    simp only [map_add]
    linear_combination hu + hv
  | mul_X p i hp =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := h i
    refine ⟨u * G (MvPolynomial.X i) + F p * v, ?_⟩
    simp only [map_mul]
    linear_combination G (MvPolynomial.X i) * hu + F p * hv

theorem difference_divides_parameter (φ : Plane →ₐ[ℂ] K) (hs : Function.Surjective φ)
    (J : K →ₐ[ℂ] K) (hfix : J (φ (MvPolynomial.X false)) = φ (MvPolynomial.X false)) :
    φ (MvPolynomial.X true) - J (φ (MvPolynomial.X true)) ∣ Polynomial.X - J Polynomial.X := by
  let d := φ (MvPolynomial.X true) - J (φ (MvPolynomial.X true))
  obtain ⟨p, hp⟩ := hs Polynomial.X
  have h (i : Bool) : d ∣ φ (MvPolynomial.X i) - (J.comp φ) (MvPolynomial.X i) := by
    change d ∣ φ (MvPolynomial.X i) - J (φ (MvPolynomial.X i))
    cases i
    · rw [hfix, sub_self]; exact dvd_zero _
    · exact dvd_refl _
  have H := diff_dvd φ (J.comp φ) d h p
  change d ∣ φ p - J (φ p) at H
  rwa [hp] at H

private def E : K →ₐ[ℂ] K := Polynomial.aeval (Polynomial.X ^ 2 : K)

private theorem even_odd (b : K) :
    ∃ p q : K, b = E p + Polynomial.X * E q := by
  have ex : E Polynomial.X = Polynomial.X ^ 2 := Polynomial.aeval_X _
  have step (b : K) (h : ∃ p q : K, b = E p + Polynomial.X * E q) :
      ∃ p q : K, b * Polynomial.X = E p + Polynomial.X * E q := by
    obtain ⟨p, q, hb⟩ := h
    refine ⟨Polynomial.X * q, p, ?_⟩
    rw [hb, map_mul, ex]
    ring
  induction b using Polynomial.induction_on with
  | C c =>
    refine ⟨Polynomial.C c, 0, ?_⟩
    have hc : E (Polynomial.C c) = Polynomial.C c := E.commutes c
    rw [hc, map_zero, mul_zero, add_zero]
  | add b b' h h' =>
    obtain ⟨p, q, hb⟩ := h
    obtain ⟨p', q', hb'⟩ := h'
    refine ⟨p + p', q + q', ?_⟩
    rw [hb, hb', map_add, map_add]
    ring
  | monomial n c ih =>
    simpa only [pow_succ, ← mul_assoc] using step _ ih

private theorem scalar_of_right_inverse (u v : K) (huv : u * v = 1) :
    ∃ c : ℂ, c ≠ 0 ∧ u = Polynomial.C c := by
  have hu : u ≠ 0 := by rintro rfl; simp at huv
  have hv : v ≠ 0 := by rintro rfl; simp at huv
  have hd := congrArg Polynomial.natDegree huv
  rw [Polynomial.natDegree_mul hu hv, Polynomial.natDegree_one] at hd
  have h : u = Polynomial.C (u.coeff 0) := by
    ext j
    cases j with
    | zero => simp
    | succ j =>
      have hz : u.coeff (j + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hz]
  exact ⟨u.coeff 0, fun he => hu (by simpa [he] using h), h⟩

theorem reflection_rigidity (φ : Plane →ₐ[ℂ] K) (hs : Function.Surjective φ)
    (hfix : Polynomial.aeval (-Polynomial.X : K) (φ (MvPolynomial.X false)) =
      φ (MvPolynomial.X false)) :
    ∃ (p : K) (c : ℂ), c ≠ 0 ∧
      φ (MvPolynomial.X true) =
        Polynomial.aeval (Polynomial.X ^ 2 : K) p + Polynomial.C c * Polynomial.X := by
  let x := (Polynomial.X : K)
  let J : K →ₐ[ℂ] K := Polynomial.aeval (-x)
  let b := φ (MvPolynomial.X true)
  have jx : J x = -x := Polynomial.aeval_X _
  have jE (p : K) : J (E p) = E p := by
    change J (Polynomial.aeval (x ^ 2) p) = Polynomial.aeval (x ^ 2) p
    rw [← Polynomial.aeval_algHom_apply J, map_pow, jx, neg_sq]
  obtain ⟨m, hm⟩ := difference_divides_parameter φ hs J hfix
  change x - J x = (b - J b) * m at hm
  obtain ⟨p, q, hb⟩ := even_odd b
  change b = E p + x * E q at hb
  have hjb : J b = E p + -x * E q := by
    rw [hb, map_add, map_mul, jx, jE, jE]
  rw [jx, hjb, hb] at hm
  have hx : x + x ≠ 0 := by
    intro he
    have h₁ := congrArg (fun f : K => f.coeff 1) he
    norm_num [x, Polynomial.coeff_add] at h₁
  have hprod : (x + x) * (E q * m) = (x + x) * 1 := by linear_combination -hm
  obtain ⟨c, hc, hq⟩ := scalar_of_right_inverse (E q) m (mul_left_cancel₀ hx hprod)
  refine ⟨p, c, hc, ?_⟩
  change b = E p + Polynomial.C c * x
  rw [hb, hq, mul_comm x]

theorem normalized_quadratic_parameter (φ : Plane →ₐ[ℂ] K) (hs : Function.Surjective φ)
    (ha : φ (MvPolynomial.X false) = Polynomial.X ^ 2) :
    ∃ (p : K) (c : ℂ), c ≠ 0 ∧
      φ (MvPolynomial.X true) =
        Polynomial.aeval (φ (MvPolynomial.X false)) p + Polynomial.C c * Polynomial.X := by
  rw [ha]
  apply reflection_rigidity φ hs
  rw [ha, map_pow, Polynomial.aeval_X, neg_sq]

end
end PlaneReflection
```
