```lean
open scoped BigOperators

noncomputable def dyadicMertens (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (ArithmeticFunction.moebius (k + 1) : ℝ)

set_option maxHeartbeats 2000000 in
theorem dyadicMertens_inverse_seed (s : ℂ) (hs : 3 < s.re) :
    HasSum (fun k : ℕ => ((dyadicMertens (k + 1) : ℂ) - (dyadicMertens k : ℂ)) *
      (((k + 1 : ℕ) : ℂ) ^ (-s))) ((riemannZeta s)⁻¹) := by
  let b (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℂ)
  let f (n : ℕ) : ℂ := b n * (n : ℂ) ^ (-s)
  have hs1 : 1 < s.re := by linarith
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs1.le
  have hprod : LSeries (1 : ℕ → ℂ) s * LSeries b s = 1 :=
    LSeries_one_mul_Lseries_moebius hs1
  have hone : LSeries (1 : ℕ → ℂ) s = riemannZeta s := by
    first
    | apply LSeries_one_eq_riemannZeta <;> assumption
    | symm; apply riemannZeta_eq_LSeries_one <;> assumption
    | have ht : LSeries (1 : ℕ → ℂ) s = ∑' n : ℕ, 1 / (n : ℂ) ^ s := by
        change (∑' n : ℕ, LSeries.term (1 : ℕ → ℂ) s n) = _
        apply tsum_congr
        intro n
        by_cases hn : n = 0
        · subst n
          simp [LSeries.term, Complex.zero_cpow hs0]
        · simp [LSeries.term, hn]
      rw [ht]
      symm
      first
      | apply zeta_eq_tsum_one_div_nat_cpow <;> assumption
      | apply riemannZeta_eq_tsum_one_div_nat_cpow <;> assumption
      | exact?
    | exact?
  rw [hone] at hprod
  have hL : LSeries b s = (riemannZeta s)⁻¹ := by
    rw [← one_div, eq_div_iff hζ]
    exact (mul_comm _ _).trans hprod
  have hterm : LSeries.term b s = f := by
    funext n
    by_cases hn : n = 0
    · subst n
      simp [LSeries.term, f, b]
    · simp [LSeries.term, f, hn, Complex.cpow_neg, div_eq_mul_inv]
  have hsum : (∑' n : ℕ, f n) = (riemannZeta s)⁻¹ := by
    change (∑' n : ℕ, LSeries.term b s n) = _ at hL
    simpa only [hterm] using hL
  have hf : Summable f := by
    by_contra hn
    exact (inv_ne_zero hζ) (hsum.symm.trans (tsum_eq_zero_of_not_summable hn))
  have hf0 : f 0 = 0 := by simp [f, b]
  have htail : (∑' k : ℕ, f (k + 1)) = (riemannZeta s)⁻¹ := by
    have h := hf.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, hf0, zero_add] at h
    exact h.trans hsum
  have hdiff (k : ℕ) :
      (dyadicMertens (k + 1) : ℂ) - (dyadicMertens k : ℂ) = b (k + 1) := by
    simp [dyadicMertens, Finset.sum_range_succ, b]
  simp only [hdiff]
  change HasSum (fun k : ℕ => f (k + 1)) _
  rw [← htail]
  exact ((summable_nat_add_iff 1).mpr hf).hasSum
```
