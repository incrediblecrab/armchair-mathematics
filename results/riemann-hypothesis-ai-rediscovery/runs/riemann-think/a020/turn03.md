```lean
open scoped BigOperators

set_option maxHeartbeats 1200000 in
theorem dyadic_moebius_inverse_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ => (ArithmeticFunction.moebius (k + 1) : ℂ) *
      ((k + 1 : ℕ) : ℂ) ^ (-s)) ((riemannZeta s)⁻¹) := by
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ)
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hv : LSeries f s = (riemannZeta s)⁻¹ := by
    dsimp only [f]
    first
    | exact?
    | rw [← one_div]; exact?
    | rw [← one_div]
      apply (eq_div_iff hz).2
      first | exact? | rw [mul_comm]; exact?
    | have hζ : LSeries (fun _ : ℕ => (1 : ℂ)) s = riemannZeta s := by
        first | exact? | symm; exact?
      rw [← one_div]
      apply (eq_div_iff hz).2
      rw [← hζ]
      first | exact? | rw [mul_comm]; exact?
    | have hζ : LSeries (fun n : ℕ => (ArithmeticFunction.zeta n : ℂ)) s =
          riemannZeta s := by first | exact? | symm; exact?
      rw [← one_div]
      apply (eq_div_iff hz).2
      rw [← hζ]
      first | exact? | rw [mul_comm]; exact?
  change (∑' n, LSeries.term f s n) = (riemannZeta s)⁻¹ at hv
  have hsum : Summable (LSeries.term f s) := by
    by_contra hn
    exact (inv_ne_zero hz) (hv.symm.trans (tsum_eq_zero_of_not_summable hn))
  have hzero : LSeries.term f s 0 = 0 := by simp [LSeries.term, f]
  have hshift := hsum.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, hzero, zero_add, hv] at hshift
  have hh := ((summable_nat_add_iff 1).mpr hsum).hasSum
  rw [hshift] at hh
  have hterm (k : ℕ) : LSeries.term f s (k + 1) =
      (ArithmeticFunction.moebius (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s) := by
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hk' : (k : ℂ) + 1 ≠ 0 := by simpa using hk
    simp [LSeries.term, f, Complex.cpow_neg, div_eq_mul_inv, hk, hk']
  simpa only [hterm] using hh
```
