import HallLittlewoodSchur.Coefficient

/-!
# The disproof

`not_stanleyConjecture`: in any expansion P_λ(x; −t) = Σ_μ c_μ(t) s_μ over partitions μ with at most
six parts, Δ · s_μ = Alt(x^{μ+δ}) contributes to the monomial x^{(11,10,9,6,5,4)} only for
μ = (6,6,6,4,4,4), with coefficient 1 (`Cf_partition`). So c_(6,6,6,4,4,4) has t¹¹ coefficient −1
(`coeff_target`), which is impossible for a polynomial in ℕ[t].
-/

namespace HallLittlewoodSchur

open MvPolynomial Finset Equiv

/-! ### The disproof -/

theorem xpow_eq_monomial (e : Fin 6 → ℕ) :
    xpow e = monomial (Finsupp.equivFunOnFinite.symm e) (1 : Polynomial ℤ) := by
  rw [monomial_eq_prod, map_one, one_mul]
  rfl

theorem δ_strictAnti : StrictAnti (δ 6) := by
  intro a b h
  revert a b
  decide

/-- Any Schur expansion of P_λ(x; −t) over partitions has, at s_{μ₀}, the coefficient read off
at x^{m₀}. -/
theorem Cf_partition (μ : Fin 6 → ℕ) (hμ : Antitone μ) :
    Cf (μ + δ 6) = if μ = mu0 then 1 else 0 := by
  split_ifs with h
  · rw [h, ← m0_eq]
    exact Cf_m0
  · apply Cf_strictAnti _ (hμ.add_strictAnti δ_strictAnti)
    intro he
    apply h
    funext i
    have := congrFun (he.trans m0_eq) i
    simp only [Pi.add_apply] at this
    omega

/-- Stanley's conjecture is false: n = 6, λ = (10, 8, 6, 4, 2, 0). -/
theorem not_stanleyConjecture : ¬ StanleyConjecture := by
  intro h
  obtain ⟨c, hpart, hP⟩ := h 6 lam0 admissible_lam0
  have h1 : ι (vdm 6) * P lam0 (-Polynomial.X) = ι (vdm 6) *
      ∑ μ ∈ c.support, ι (C ((c μ).map (Nat.castRingHom ℤ))) * schur μ := by rw [hP]
  rw [vdm_mul_P, Finset.mul_sum] at h1
  have h2 : ∀ μ ∈ c.support, ι (vdm 6) * (ι (C ((c μ).map (Nat.castRingHom ℤ))) * schur μ) =
      ι (C ((c μ).map (Nat.castRingHom ℤ)) * alt (xpow (μ + δ 6))) := by
    intro μ _
    rw [map_mul, ← vdm_mul_schur]
    ring
  rw [Finset.sum_congr rfl h2, ← map_sum] at h1
  have h3 := IsFractionRing.injective (Poly 6) (RatFn 6) h1
  have h4 : (coeff (Finsupp.equivFunOnFinite.symm m0)
      (alt (xpow lam0 * ∏ i, ∏ j ∈ Ioi i, ((X i : Poly 6) - C (-Polynomial.X) * X j)))).coeff 11 =
      (coeff (Finsupp.equivFunOnFinite.symm m0) (∑ μ ∈ c.support,
        C ((c μ).map (Nat.castRingHom ℤ)) * alt (xpow (μ + δ 6)))).coeff 11 := by rw [h3]
  rw [coeff_target, coeff_sum, Polynomial.finsetSum_coeff] at h4
  have hterm : ∀ μ ∈ c.support,
      (coeff (Finsupp.equivFunOnFinite.symm m0)
        (C ((c μ).map (Nat.castRingHom ℤ)) * alt (xpow (μ + δ 6)))).coeff 11 =
      if mu0 = μ then (((c μ).coeff 11 : ℕ) : ℤ) else 0 := by
    intro μ hμ
    rw [coeff_C_mul, xpow_eq_monomial, coeff_alt_monomial, Finsupp.coe_equivFunOnFinite_symm,
      Cf_partition μ (hpart μ hμ)]
    by_cases hm : μ = mu0
    · rw [if_pos hm, if_pos hm.symm]
      simp [Polynomial.coeff_map]
    · rw [if_neg hm, if_neg (Ne.symm hm)]
      simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq] at h4
  split_ifs at h4 <;> omega

end HallLittlewoodSchur
