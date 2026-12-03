```lean
theorem cpow_neg_dyadic_enclosure (m : ℕ) {b : ℝ} (hb : 1 ≤ b)
    {s u v : ℂ} (hs : 0 ≤ s.re) {ε η : ℝ}
    (hu : ‖(2 : ℂ) ^ (-s) - u‖ ≤ ε)
    (hv : ‖(b : ℂ) ^ (-s) - v‖ ≤ η) :
    ‖(((2 : ℝ) ^ m * b : ℝ) : ℂ) ^ (-s) -
      (u / ((1 + ε : ℝ) : ℂ)) ^ m * v‖ ≤ 2 * (m : ℝ) * ε + η := by
  have he (r : ℝ) (hr : 0 < r) :
      (r : ℂ) ^ (-s) = Complex.exp ((Real.log r : ℂ) * (-s)) := by
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [Complex.cpow_def, if_neg hr', ← Complex.ofReal_log hr.le]
  have hmul (r q : ℝ) (hr : 0 < r) (hq : 0 < q) :
      ((r * q : ℝ) : ℂ) ^ (-s) = (r : ℂ) ^ (-s) * (q : ℂ) ^ (-s) := by
    rw [he (r * q) (mul_pos hr hq), he r hr, he q hq, Real.log_mul hr.ne' hq.ne',
      Complex.ofReal_add, add_mul, Complex.exp_add]
  have hn (r : ℝ) (hr : 1 ≤ r) : ‖(r : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [he r (by linarith), Complex.norm_exp, Real.exp_le_one_iff]
    simpa [Complex.mul_re] using
      mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hr) (neg_nonpos.mpr hs)
  let x : ℂ := ((2 : ℝ) : ℂ) ^ (-s)
  let y : ℂ := (b : ℂ) ^ (-s)
  let w : ℂ := u / ((1 + ε : ℝ) : ℂ)
  have hx : ‖x‖ ≤ 1 := hn 2 (by norm_num)
  have hy : ‖y‖ ≤ 1 := hn b hb
  have hxu : ‖x - u‖ ≤ ε := by simpa [x] using hu
  have hε : 0 ≤ ε := (norm_nonneg _).trans hxu
  have hpos : 0 < 1 + ε := by linarith
  have hnR (r : ℝ) (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
    simp [Real.norm_eq_abs, abs_of_nonneg hr]
  have hnu : ‖u‖ ≤ 1 + ε := calc
    ‖u‖ = ‖x - (x - u)‖ := by congr 1 <;> ring
    _ ≤ ‖x‖ + ‖x - u‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add hx hxu
  -- Damping by a real scalar keeps the rational approximation in the unit disk.
  have hw : ‖w‖ ≤ 1 := by
    change ‖u / ((1 + ε : ℝ) : ℂ)‖ ≤ 1
    rwa [norm_div, hnR _ hpos.le, div_le_one hpos]
  have hD : ((1 + ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have huD : w * ((1 + ε : ℝ) : ℂ) = u := div_mul_cancel₀ _ hD
  have hud : u - w = w * (ε : ℂ) := calc
    u - w = w * ((1 + ε : ℝ) : ℂ) - w := by rw [huD]
    _ = _ := by push_cast <;> ring
  have hxw : ‖x - w‖ ≤ 2 * ε := calc
    ‖x - w‖ = ‖(x - u) + (u - w)‖ := by congr 1 <;> ring
    _ ≤ ‖x - u‖ + ‖u - w‖ := norm_add_le _ _
    _ = ‖x - u‖ + ‖w‖ * ε := by rw [hud, norm_mul, hnR ε hε]
    _ ≤ _ := by linarith only [hxu, mul_le_mul_of_nonneg_right hw hε]
  have hwp (k : ℕ) : ‖w ^ k‖ ≤ 1 := by
    simpa only [norm_pow, one_pow] using pow_le_pow_left₀ (norm_nonneg w) hw k
  have hp (k : ℕ) : ‖x ^ k - w ^ k‖ ≤ 2 * (k : ℝ) * ε := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        ‖x ^ (k + 1) - w ^ (k + 1)‖ =
            ‖(x ^ k - w ^ k) * x + w ^ k * (x - w)‖ := by
          congr 1 <;> simp only [pow_succ] <;> ring
        _ ≤ ‖(x ^ k - w ^ k) * x‖ + ‖w ^ k * (x - w)‖ := norm_add_le _ _
        _ = ‖x ^ k - w ^ k‖ * ‖x‖ + ‖w ^ k‖ * ‖x - w‖ := by rw [norm_mul, norm_mul]
        _ ≤ (2 * (k : ℝ) * ε) * 1 + 1 * (2 * ε) :=
          add_le_add (mul_le_mul ih hx (norm_nonneg _) (by positivity))
            (mul_le_mul (hwp k) hxw (norm_nonneg _) zero_le_one)
        _ = _ := by push_cast <;> ring
  have hb0 : 0 < b := by linarith
  have hid (k : ℕ) : (((2 : ℝ) ^ k * b : ℝ) : ℂ) ^ (-s) = x ^ k * y := by
    induction k with
    | zero => simp [y]
    | succ k ih =>
      rw [show (2 : ℝ) ^ (k + 1) * b = 2 * (2 ^ k * b) by rw [pow_succ]; ring,
        hmul 2 _ (by norm_num) (mul_pos (pow_pos (by norm_num) k) hb0), ih, pow_succ]
      change x * (x ^ k * y) = x ^ k * x * y
      ring
  rw [hid m]
  change ‖x ^ m * y - w ^ m * v‖ ≤ _
  calc
    _ = ‖(x ^ m - w ^ m) * y + w ^ m * (y - v)‖ := by congr 1 <;> ring
    _ ≤ ‖(x ^ m - w ^ m) * y‖ + ‖w ^ m * (y - v)‖ := norm_add_le _ _
    _ = ‖x ^ m - w ^ m‖ * ‖y‖ + ‖w ^ m‖ * ‖y - v‖ := by rw [norm_mul, norm_mul]
    _ ≤ (2 * (m : ℝ) * ε) * 1 + 1 * η :=
      add_le_add (mul_le_mul (hp m) hy (norm_nonneg _) (by positivity))
        (mul_le_mul (hwp m) hv (norm_nonneg _) zero_le_one)
    _ = _ := by ring
```
