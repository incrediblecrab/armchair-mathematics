```lean
noncomputable def pickEvenFactor (s : ℂ) (j : ℕ) : ℂ :=
  (s - (↑(2 * (j : ℝ)) : ℂ)) / (s - 1 + (↑(2 * (j : ℝ)) : ℂ))

theorem pick_even_factor_decay {s : ℂ} (hs : 1 / 2 < s.re) {j : ℕ}
    (hj : 1 ≤ j) (hsize : ‖s - 1‖ ≤ (j : ℝ)) :
    ‖pickEvenFactor s j‖ ≤
      Real.exp (((2 * s.re - 1) / 6) *
        (Real.log (j : ℝ) - Real.log ((j : ℝ) + 1))) := by
  let x : ℝ := 2 * (j : ℝ)
  let d : ℂ := s - 1 + (x : ℂ)
  let r : ℝ := ‖pickEvenFactor s j‖
  let a : ℝ := (2 * s.re - 1) / 6
  have hJ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : 0 < (j : ℝ) := by linarith
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ha : 0 < a := by dsimp [a]; linarith
  have hdre : 0 < d.re := by
    simp only [d, x, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    linarith
  have hd := hdre.trans_le (Complex.re_le_norm d)
  have hid : (1 - r ^ 2) * ‖d‖ ^ 2 = (2 * s.re - 1) * (2 * x - 1) := by
    change (1 - ‖(s - (x : ℂ)) / d‖ ^ 2) * ‖d‖ ^ 2 = _
    rw [norm_div, div_pow, sub_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')]
    simp only [d, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.sub_re,
      Complex.add_im, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hgap : 0 ≤ 1 - r ^ 2 := by
    have hp : 0 < (2 * s.re - 1) * (2 * x - 1) :=
      mul_pos (by linarith) (by dsimp [x]; linarith)
    by_contra! hn
    linarith only [hid, hp, mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg ‖d‖)]
  have hden : ‖d‖ ≤ 3 * (j : ℝ) := calc
    ‖d‖ ≤ ‖s - 1‖ + ‖(x : ℂ)‖ := norm_add_le _ _
    _ ≤ 3 * (j : ℝ) := by
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
      dsimp only [x]
      linarith
  have hhi := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg d) hden 2) hgap
  have hlo : (2 * s.re - 1) * (3 * (j : ℝ)) ≤ (2 * s.re - 1) * (2 * x - 1) :=
    mul_le_mul_of_nonneg_left (by dsimp [x]; linarith) (by linarith)
  have hq : 2 * s.re - 1 ≤ (1 - r ^ 2) * (3 * (j : ℝ)) := by
    apply (mul_le_mul_iff_left₀ (show 0 < 3 * (j : ℝ) by positivity)).mp
    nlinarith only [hid, hhi, hlo]
  have hr : r ≤ 1 - a / (j : ℝ) := by
    have h := (div_le_iff₀ hj0).2
      (show a ≤ (1 - r ^ 2) / 2 * (j : ℝ) by dsimp only [a]; linarith only [hq])
    nlinarith only [h, sq_nonneg (1 - r)]
  have hj1 : 0 < (j : ℝ) + 1 := by positivity
  have hl := Real.log_le_sub_one_of_pos (div_pos hj1 hj0)
  rw [Real.log_div hj1.ne' hj0.ne',
    show ((j : ℝ) + 1) / (j : ℝ) - 1 = 1 / (j : ℝ) by field_simp [hj0.ne'] <;> ring] at hl
  change r ≤ Real.exp (a * _)
  calc
    r ≤ 1 - a / (j : ℝ) := hr
    _ ≤ Real.exp (-(a / (j : ℝ))) := by
      linarith only [Real.add_one_le_exp (-(a / (j : ℝ)))]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        -(a / (j : ℝ)) = -(a * (1 / (j : ℝ))) := by simp only [div_eq_mul_inv, one_mul]
        _ ≤ -(a * (Real.log ((j : ℝ) + 1) - Real.log (j : ℝ))) :=
          neg_le_neg (mul_le_mul_of_nonneg_left hl ha.le)
        _ = _ := by ring

theorem pick_even_product_decay {s : ℂ} (hs : 1 / 2 < s.re) {J : ℕ}
    (hJ : 1 ≤ J) (hsize : ‖s - 1‖ ≤ (J : ℝ)) (n : ℕ) :
    (∏ k ∈ Finset.range n, ‖pickEvenFactor s (J + k)‖) ≤
      Real.exp (((2 * s.re - 1) / 6) *
        (Real.log (J : ℝ) - Real.log ((J : ℝ) + (n : ℝ)))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    have hn : (J : ℝ) ≤ ((J + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right J n
    have hf := pick_even_factor_decay hs (j := J + n) (by omega) (hsize.trans hn)
    refine (mul_le_mul ih hf (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    push_cast
    congr 1 <;> ring_nf

theorem pick_even_product_eventually_small {s : ℂ} (hs : 1 / 2 < s.re) {J : ℕ}
    (hJ : 1 ≤ J) (hsize : ‖s - 1‖ ≤ (J : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (∏ k ∈ Finset.range n, ‖pickEvenFactor s (J + k)‖) < ε := by
  let a : ℝ := (2 * s.re - 1) / 6
  have ha : 0 < a := by dsimp [a]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (Real.log (J : ℝ) - Real.log ε / a))
  refine ⟨N, fun n hn => (pick_even_product_decay hs hJ hsize n).trans_lt ?_⟩
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbig : Real.exp (Real.log (J : ℝ) - Real.log ε / a) < (J : ℝ) + (n : ℝ) := by
    linarith only [hN, hNn, Nat.cast_nonneg (α := ℝ) J]
  have hlog := Real.log_lt_log (Real.exp_pos _) hbig
  rw [Real.log_exp] at hlog
  change Real.exp (a * _) < ε
  calc
    _ < Real.exp (Real.log ε) := by
      apply Real.exp_lt_exp.mpr
      calc
        _ < a * (Real.log ε / a) := mul_lt_mul_of_pos_left (by linarith only [hlog]) ha
        _ = _ := by field_simp [ha.ne']
    _ = ε := Real.exp_log hε
```
