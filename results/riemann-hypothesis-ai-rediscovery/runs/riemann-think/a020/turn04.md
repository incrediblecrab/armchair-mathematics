```lean
open ArithmeticFunction
open scoped BigOperators

set_option maxHeartbeats 12000000 in
theorem dyadic_moebius_inverse_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ => (ArithmeticFunction.moebius (k + 1) : ℂ) *
      ((k + 1 : ℕ) : ℂ) ^ (-s)) ((riemannZeta s)⁻¹) := by
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.moebius n : ℂ)
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have H : HasSum (LSeries.term f s) ((riemannZeta s)⁻¹) := by
    first
    | simpa only [f, one_div] using (LSeriesHasSum_moebius hs)
    | simpa only [f, one_div] using (LSeriesHasSum_moebius s hs)
    | change LSeriesHasSum (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) s
        ((riemannZeta s)⁻¹)
      first | exact? | rw [← one_div]; exact?
    | have hv : LSeries f s = (riemannZeta s)⁻¹ := by
        first
        | simpa only [f, one_div] using (LSeries_moebius_eq_inv_riemannZeta hs)
        | simpa only [f, one_div] using (LSeries_moebius_eq hs)
        | rw [← one_div]
          apply (eq_div_iff hz).mpr
          let M : ArithmeticFunction ℂ := ArithmeticFunction.moebius
          let Z : ArithmeticFunction ℂ := ArithmeticFunction.zeta
          have hZ : LSeries Z s = riemannZeta s := by
            change LSeries (fun n : ℕ => (ArithmeticFunction.zeta n : ℂ)) s = riemannZeta s
            first
            | exact LSeries_zeta_eq_riemannZeta hs
            | exact (LSeriesHasSum_zeta hs).tsum_eq
            | exact?
            | symm; exact?
            | calc
                _ = LSeries (1 : ℕ → ℂ) s := by
                  apply tsum_congr
                  intro n
                  by_cases hn : n = 0 <;> simp [LSeries.term, ArithmeticFunction.zeta, hn]
                _ = riemannZeta s := by
                  first | exact (LSeriesHasSum_one hs).tsum_eq | exact? | symm; exact?
          change LSeries M s * riemannZeta s = 1
          rw [← hZ]
          first
          | exact LSeries_moebius_mul_LSeries_zeta hs
          | rw [mul_comm]; exact LSeries_zeta_mul_LSeries_moebius hs
          | change LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) s *
              LSeries (fun n : ℕ => (ArithmeticFunction.zeta n : ℂ)) s = 1
            first | exact? | rw [mul_comm]; exact?
          | have hMs : LSeriesSummable M s := by
              change LSeriesSummable (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) s
              first | exact LSeriesSummable_moebius hs | exact?
            have hZs : LSeriesSummable Z s := by
              by_contra hn
              exact hz (hZ.symm.trans (tsum_eq_zero_of_not_summable
                (show ¬ Summable (LSeries.term Z s) from hn)))
            have hmul : LSeries M s * LSeries Z s =
                LSeries (M * Z : ArithmeticFunction ℂ) s := by
              first
              | exact (LSeries_convolution hMs hZs).symm
              | exact LSeries_mul_LSeries hMs hZs
              | exact?
              | symm; exact?
            have hunit : M * Z = 1 := by
              first
              | simp [M, Z]; done
              | have h : ArithmeticFunction.moebius *
                    (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 := by
                  first | simp; done | exact?
                dsimp only [M, Z]
                exact_mod_cast h
            rw [hmul, hunit]
            first
            | exact?
            | change (∑' n, LSeries.term (⇑(1 : ArithmeticFunction ℂ)) s n) = 1
              rw [tsum_eq_single 1]
              · simp [LSeries.term]
              · intro n hn
                simp [LSeries.term, ArithmeticFunction.one_apply, hn, Ne.symm hn]
      change (∑' n, LSeries.term f s n) = (riemannZeta s)⁻¹ at hv
      have hsum : Summable (LSeries.term f s) := by
        by_contra hn
        exact (inv_ne_zero hz) (hv.symm.trans (tsum_eq_zero_of_not_summable hn))
      exact hv ▸ hsum.hasSum
  have hzero : LSeries.term f s 0 = 0 := by simp [LSeries.term]
  have hshift := H.summable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, hzero, zero_add, H.tsum_eq] at hshift
  have hh := ((summable_nat_add_iff 1).mpr H.summable).hasSum
  rw [hshift] at hh
  have hterm (k : ℕ) : LSeries.term f s (k + 1) =
      (ArithmeticFunction.moebius (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s) := by
    have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hk' : (k : ℂ) + 1 ≠ 0 := by simpa using hk
    simp [LSeries.term, f, Complex.cpow_neg, div_eq_mul_inv, hk, hk']
  simpa only [hterm] using hh
```
