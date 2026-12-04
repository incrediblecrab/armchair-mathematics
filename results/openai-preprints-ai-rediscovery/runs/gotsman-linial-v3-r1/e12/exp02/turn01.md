```lean
theorem wtCascade (ρ e o : ℝ) (J : ℕ → ℝ)
    (hρ : 0 < ρ) (he : 0 ≤ e) (ho : 0 ≤ o)
    (hactive : e + o ≤ ρ) (hz : 0 ≤ 1 - ρ - e)
    (h0 : J 0 = 0)
    (hs : ∀ l, J (l+1) = e + o + (1-ρ-e) * J l)
    (L : ℕ) (hL : 1 ≤ (L : ℝ) * ρ) :
    J L = (e+o) * (1-(1-ρ-e)^L) / (ρ+e) ∧
      (1-Real.exp (-1)) * (4/9 * (e+2*o)) ≤ ρ * J L := by
  have hd : 0 < ρ + e := by linarith
  have formula (m : ℕ) : J m = (e+o) * (1-(1-ρ-e)^m) / (ρ+e) := by
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [hs, ih, pow_succ]
      field_simp [hd.ne'] <;> ring
  refine ⟨formula L, ?_⟩
  have hbase : 1-ρ-e ≤ Real.exp (-(ρ+e)) := by
    linarith only [Real.add_one_le_exp (-(ρ+e))]
  have hpow := pow_le_pow_left₀ hz hbase L
  rw [← Real.exp_nat_mul] at hpow
  have hexp : Real.exp ((L : ℝ) * -(ρ+e)) ≤ Real.exp (-1) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [hL, mul_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L) he]
  have hprob : 1 - Real.exp (-1) ≤ 1-(1-ρ-e)^L := by linarith only [hpow, hexp]
  have hfactor : 4/9 * (e+2*o) * (ρ+e) ≤ ρ * (e+o) := by
    nlinarith only [sq_nonneg (e-o), mul_nonneg (show 0 ≤ 5*e+o by positivity)
      (sub_nonneg.mpr hactive)]
  have hnon : 0 ≤ 1 - Real.exp (-1) := by
    have := Real.exp_le_exp.mpr (show (-1:ℝ) ≤ 0 by norm_num)
    simpa using sub_nonneg.mpr this
  rw [formula, ← mul_div_assoc, le_div_iff₀ hd]
  nlinarith only [mul_le_mul_of_nonneg_left hfactor hnon,
    mul_le_mul_of_nonneg_left hprob (mul_nonneg hρ.le (add_nonneg he ho))]

#check Finset.prod_add
#check Finset.prod_one_add
#check Finset.sum_powerset
#check Finset.univ_powerset
#check Fintype.card_pi
#check Finset.sum_comm
#check Finset.sum_filter
#check Finset.sum_bij'
#check Real.sq_sqrt
#check Finset.prod_ite_zero
#check Finset.prod_eq_zero
#check Finset.prod_mul_distrib
#check Finset.sum_div
#check Finset.sum_ite_irrel
```
