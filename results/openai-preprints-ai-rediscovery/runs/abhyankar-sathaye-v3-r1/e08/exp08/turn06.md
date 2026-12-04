```lean
open MvPolynomial

theorem normalJac_prime_hits_eigenaxis {n : ℕ}
    (e : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ)
    (D : MvPolynomial (Fin n) ℂ →+ MvPolynomial (Fin n) ℂ)
    (hD : ∀ u v, D (u * v) = u * D v + v * D u)
    (hC : ∀ a : ℂ, D (C a) = 0)
    (hx : ∀ i, ∃ a : ℂ, D (e (X i)) = C a * e (X i))
    {H : MvPolynomial (Fin n) ℂ} (hp : Prime H) {l : ℂ}
    (hH : D H = C l * H)
    (hdiv : ∀ u, D u = C l * u → H ∣ u) :
    ∃ i : Fin n, H ∣ e (X i) := by
  classical
  by_contra hn
  let R := MvPolynomial (Fin n) ℂ
  have ec (c : ℂ) : e (C c) = C c := e.commutes c
  let T : Submonoid R :=
    { carrier := {u | (∃ a : ℂ, D (e u) = C a * e u) ∧ ¬ H ∣ e u}
      one_mem' := by
        change (∃ a : ℂ, D (e 1) = C a * e 1) ∧ ¬ H ∣ e 1
        rw [map_one]
        exact ⟨⟨0, by simpa using hC 1⟩,
          fun hd => hp.irreducible.not_isUnit (isUnit_of_dvd_unit hd isUnit_one)⟩
      mul_mem' := by
        rintro u v ⟨⟨a, ha⟩, hu⟩ ⟨⟨b, hb⟩, hv⟩
        change (∃ c : ℂ, D (e (u * v)) = C c * e (u * v)) ∧ ¬ H ∣ e (u * v)
        rw [map_mul]
        refine ⟨⟨a + b, ?_⟩, fun hd => (hp.dvd_or_dvd hd).elim hu hv⟩
        rw [hD, ha, hb, map_add]
        ring }
  have xt (i : Fin n) : (X i : R) ∈ T :=
    ⟨hx i, fun hd => hn ⟨i, hd⟩⟩
  have ct (a : ℂ) (ha : a ≠ 0) : (C a : R) ∈ T := by
    change (∃ c : ℂ, D (e (C a)) = C c * e (C a)) ∧ ¬ H ∣ e (C a)
    rw [ec]
    exact ⟨⟨0, by simp [hC]⟩, fun hd => hp.irreducible.not_isUnit
      (isUnit_of_dvd_unit hd ((isUnit_iff_ne_zero.mpr ha).map C))⟩
  have mt (v : Fin n →₀ ℕ) (a : ℂ) (ha : a ≠ 0) : monomial v a ∈ T := by
    rw [monomial_eq]
    apply T.mul_mem (ct a ha)
    change (∏ i ∈ v.support, (X i : R) ^ v i) ∈ T
    exact T.prod_mem fun i _ => T.pow_mem (xt i) _
  let P := e.symm H
  have hP : e P = H := e.apply_symm_apply H
  have eig (v : Fin n →₀ ℕ) :
      ∃ c : ℂ, D (e (monomial v (P.coeff v))) = C c * e (monomial v (P.coeff v)) := by
    by_cases hz : P.coeff v = 0
    · exact ⟨0, by simp [hz]⟩
    · exact (mt v _ hz).1
  choose w hw using eig
  have hsum : H = ∑ v ∈ P.support, e (monomial v (P.coeff v)) := by
    simpa only [map_sum, hP] using congrArg e P.as_sum
  have he : C l * P = ∑ v ∈ P.support, C (w v) * monomial v (P.coeff v) := by
    apply e.injective
    calc
      e (C l * P) = D H := by rw [map_mul, ec, hP, hH]
      _ = ∑ v ∈ P.support, D (e (monomial v (P.coeff v))) := by
        exact (congrArg D hsum).trans (map_sum D _ _)
      _ = e _ := by simp only [hw, map_sum, map_mul, ec]
  apply hp.ne_zero
  suffices hh : P = 0 by rw [← hP, hh, map_zero]
  apply MvPolynomial.ext
  intro v
  rw [coeff_zero]
  by_contra hv
  have hmem : v ∈ P.support := Finsupp.mem_support_iff.mpr hv
  have hcoef := congrArg (fun t : R => t.coeff v) he
  change (C l * P).coeff v = (∑ k ∈ P.support, C (w k) * monomial k (P.coeff k)).coeff v at hcoef
  rw [coeff_C_mul, coeff_sum, Finset.sum_eq_single v] at hcoef
  · have hh : l * P.coeff v = w v * P.coeff v := by
      simpa [coeff_C_mul, coeff_monomial] using hcoef
    have hl := mul_right_cancel₀ hv hh
    exact (mt v _ hv).2 (hdiv _ (by rw [hw, hl]))
  · intro j _ hj
    simp [coeff_C_mul, coeff_monomial, hj, Ne.symm hj]
  · exact fun h => (h hmem).elim
```
