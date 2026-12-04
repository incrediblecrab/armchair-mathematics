```lean
open scoped BigOperators

#find LSeries _ _ = (riemannZeta _)⁻¹
#find LSeries _ _ * riemannZeta _ = 1
#find riemannZeta _ * LSeries _ _ = 1
#find LSeries _ _ * LSeries _ _ = 1
#find LSeries _ _ = riemannZeta _

noncomputable def dyadicMertens (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (ArithmeticFunction.moebius (k + 1) : ℝ)

set_option maxHeartbeats 2000000 in
theorem dyadicMertens_inverse_seed (s : ℂ) (hs : 3 < s.re) :
    HasSum (fun k : ℕ => ((dyadicMertens (k + 1) : ℂ) - (dyadicMertens k : ℂ)) *
      (((k + 1 : ℕ) : ℂ) ^ (-s))) ((riemannZeta s)⁻¹) := by
  let b (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℂ)
  let f (n : ℕ) : ℂ := b n * (n : ℂ) ^ (-s)
  have hdiff (k : ℕ) :
      (dyadicMertens (k + 1) : ℂ) - (dyadicMertens k : ℂ) = b (k + 1) := by
    simp [dyadicMertens, Finset.sum_range_succ, b]
  have hterm : LSeries.term b s = f := by
    funext n
    by_cases hn : n = 0
    · subst n
      simp [LSeries.term, f, b]
    · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      simp [LSeries.term, f, hn, hn', Complex.cpow_neg, div_eq_mul_inv]
  have hf : Summable f := by
    apply (show Summable (fun n : ℕ => ((n : ℝ)^2)⁻¹) from
      Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).of_norm_bounded
    intro n
    by_cases hn : n = 0
    · subst n
      simp [f, b]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn0 : 0 < (n : ℝ) := by linarith
    have hb : ‖b n‖ ≤ 1 := by
      have hh := abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := n))
      have hv : ArithmeticFunction.moebius n = -1 ∨ ArithmeticFunction.moebius n = 0 ∨
          ArithmeticFunction.moebius n = 1 := by omega
      rcases hv with h | h | h <;> norm_num [b, h]
    have hp : ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hn0 (-s)
    calc
      ‖f n‖ = ‖b n‖ * (n : ℝ) ^ (-s.re) := by rw [f, norm_mul, hp]
      _ ≤ (n : ℝ) ^ (-s.re) := mul_le_of_le_one_left (Real.rpow_nonneg hn0.le _) hb
      _ ≤ (n : ℝ) ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ = ((n : ℝ)^2)⁻¹ := by rw [Real.rpow_neg hn0.le] <;> norm_num
  have hs1 : 1 < s.re := by linarith
  have hLs : LSeriesSummable b s := by
    change Summable (LSeries.term b s)
    rwa [hterm]
  have hL : LSeries b s = (riemannZeta s)⁻¹ := by
    dsimp only [b]
    first
    | exact?
    | rw [← one_div]; exact?
    | rw [← one_div, eq_div_iff (riemannZeta_ne_zero_of_one_le_re hs1.le)]
      first
      | exact?
      | rw [mul_comm]; exact?
      | have hZ : LSeries (fun _ : ℕ => (1 : ℂ)) s = riemannZeta s := by
          first | exact? | symm; exact?
        rw [← hZ]
        first | exact? | rw [mul_comm]; exact?
  have hsum : (∑' n : ℕ, f n) = (riemannZeta s)⁻¹ := by
    change (∑' n : ℕ, LSeries.term b s n) = _ at hL
    simpa only [hterm] using hL
  have hf0 : f 0 = 0 := by simp [f, b]
  have ht := hf.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, hf0, zero_add, hsum] at ht
  simp only [hdiff]
  change HasSum (fun k : ℕ => f (k + 1)) _
  rw [← ht]
  exact ((summable_nat_add_iff 1).mpr hf).hasSum
```
