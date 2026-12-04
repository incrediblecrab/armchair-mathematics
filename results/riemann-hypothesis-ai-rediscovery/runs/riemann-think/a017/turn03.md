```lean
open Filter
open scoped Topology

theorem zeta_eta_pair_finite_error {s : ℂ} (hs : 1 / 2 < s.re) (hi : 0 < s.im)
    {N : ℕ} (hN : 0 < N) :
    ‖(1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s -
      ∑ k ∈ Finset.range N,
        ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) -
         (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))‖ ≤
      2 * ‖s‖ / Real.sqrt (N : ℝ) := by
  let u (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(3 / 2) : ℝ)
  let B (n : ℕ) : ℝ := 2 / Real.sqrt (n : ℝ)
  have hexp (t : ℝ) (ht : 0 ≤ t) :
      t ^ (-(3 / 2) : ℝ) = ((Real.sqrt t) ^ 3)⁻¹ := by
    rw [Real.rpow_neg ht, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul ht] <;> norm_num
  have hstep (n : ℕ) (hn : 0 < n) : u n ≤ B n - B (n + 1) := by
    let x := Real.sqrt (n : ℝ)
    let y := Real.sqrt ((n : ℝ) + 1)
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hx : 0 < x := Real.sqrt_pos.2 hn'
    have hy : 0 < y := Real.sqrt_pos.2 (by positivity)
    have hxy : x ≤ y := Real.sqrt_le_sqrt (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
    have hx2 : x ^ 2 = (n : ℝ) := Real.sq_sqrt hn'.le
    have hy2 : y ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hid : (y - x) * (y + x) = 1 := by nlinarith only [hx2, hy2]
    have hquad : x * (y + x) ≤ 2 * y ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2 * y + x by linarith)]
    have hlin : x ≤ 2 * y ^ 2 * (y - x) := by
      apply (mul_le_mul_iff_right₀ (add_pos hy hx)).mp
      rw [mul_assoc (2 * y ^ 2), hid, mul_one]
      exact hquad
    simp only [u, B, Nat.cast_add, Nat.cast_one]
    rw [hexp _ (by positivity)]
    change (y ^ 3)⁻¹ ≤ 2 / x - 2 / y
    calc
      (y ^ 3)⁻¹ = 1 / y ^ 3 := (one_div _).symm
      _ ≤ (2 * (y - x)) / (x * y) := by
        apply (div_le_div_iff₀ (pow_pos hy _) (mul_pos hx hy)).2
        nlinarith only [mul_le_mul_of_nonneg_right hlin hy.le]
      _ = 2 / x - 2 / y := by field_simp [hx.ne', hy.ne'] <;> ring
  have hpartial (K : ℕ) :
      (∑ k ∈ Finset.range K, u (k + N)) ≤ B N - B (K + N) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, show K.succ + N = (K + N) + 1 by omega]
      linarith only [ih, hstep (K + N) (by omega)]
  have hu : Summable u := by
    have h : Summable (fun k : ℕ => (k : ℝ) ^ (-(3 / 2) : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    simpa [u] using (summable_nat_add_iff 1).mpr h
  have hshift : Summable (fun k : ℕ => u (k + N)) := (summable_nat_add_iff N).mpr hu
  have htail : (∑' k : ℕ, u (k + N)) ≤ B N := by
    apply le_of_tendsto_of_tendsto' hshift.hasSum.tendsto_sum_nat
      (tendsto_const_nhds (x := B N))
    intro K
    exact (hpartial K).trans (sub_le_self _ (div_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  calc
    _ ≤ ‖s‖ * ∑' k : ℕ, u (k + N) := zeta_eta_pair_enclosure hs hi N
    _ ≤ ‖s‖ * B N := mul_le_mul_of_nonneg_left htail (norm_nonneg _)
    _ = _ := by dsimp only [B]; ring
```
