```lean
/-- A bound for the moving Cauchy row at every positive integer scale controls
the unsmoothed tail. If `T k - T (k+1) = μ(k)/k`, the weighted sum is `2*n`
times the signed zeroth row with denominator `n^2 + k^2 - 1`. -/
theorem moving_cauchy_row_tail_comparison (T B : ℕ → ℝ)
    (hT : Filter.Tendsto T Filter.atTop (nhds 0))
    (hB : ∀ n, 0 ≤ B n) (hdec : ∀ n, 0 < n → B (n + 1) ≤ B n) :
    let w (n j : ℕ) : ℝ := 2 * (n : ℝ) * ((n : ℝ) + j) /
      ((n : ℝ)^2 + ((n : ℝ) + j)^2 - 1)
    (∀ n : ℕ, 0 < n →
      |∑ j ∈ Finset.range n, w n j * (T (n+j) - T (n+j+1))| ≤
        (4/5) * (B n - B (n+n))) →
    ∀ n : ℕ, 0 < n → |T n| ≤ B n := by
  let w (n j : ℕ) : ℝ := 2 * (n : ℝ) * ((n : ℝ) + j) /
    ((n : ℝ)^2 + ((n : ℝ) + j)^2 - 1)
  let R (F : ℕ → ℝ) (n k : ℕ) : ℝ :=
    ∑ j ∈ Finset.range k, w n j * (F (n+j) - F (n+j+1))
  change (∀ n : ℕ, 0 < n → |R T n n| ≤ (4/5) * (B n - B (n+n))) →
    ∀ n : ℕ, 0 < n → |T n| ≤ B n
  intro hrow N hN
  have den (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 < x) :
      0 < (n : ℝ)^2 + x^2 - 1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith only [hn', sq_nonneg ((n : ℝ) - 1), sq_pos_of_pos hx]
  have wt (n j : ℕ) (hn : 0 < n) : 0 < w n j ∧ w n (j+1) ≤ w n j := by
    let x : ℝ := (n : ℝ) + j
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hx : (n : ℝ) ≤ x := by
      dsimp only [x]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hx' := hn'.trans_le hx
    have hd := den n hn x hx'
    have hd' := den n hn (x+1) (by linarith)
    have hnext : (n : ℝ) + ((j+1 : ℕ) : ℝ) = x+1 := by simp [x, add_assoc]
    constructor
    · exact div_pos (mul_pos (mul_pos (by norm_num) hn') hx') hd
    · have h : (x+1) / ((n : ℝ)^2 + (x+1)^2 - 1) ≤
          x / ((n : ℝ)^2 + x^2 - 1) := by
        apply (div_le_div_iff₀ hd' hd).2
        nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hx'.le hn'.le), hx'.le]
      dsimp only [w]
      rw [hnext]
      simpa only [mul_div_assoc] using
        mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * (n : ℝ) by positivity)
  have end_weight (n : ℕ) (hn : 0 < n) : 4/5 ≤ w n n := by
    dsimp only [w]
    apply (le_div_iff₀ (den n hn _ (by positivity))).2
    nlinarith
  have barrier (n : ℕ) (hn : 0 < n) : (4/5) * (B n - B (n+n)) ≤ R B n n := by
    have telescope (k : ℕ) : (∑ j ∈ Finset.range k, (B (n+j) - B (n+j+1))) =
        B n - B (n+k) := by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    have hm : Antitone (w n) := antitone_nat_of_succ_le (fun j => (wt n j hn).2)
    rw [← telescope n, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right
      ((end_weight n hn).trans (hm (Finset.mem_range.mp hj).le))
      (sub_nonneg.mpr (hdec (n+j) (by omega)))
  have abel (F : ℕ → ℝ) (b : ℝ) (n k : ℕ) :
      w n 0 * (F n - b) = R F n k +
        (∑ j ∈ Finset.range k, (w n j - w n (j+1)) * (F (n+j+1) - b)) +
        w n k * (F (n+k) - b) := by
    dsimp only [R]
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Finset.sum_range_succ]
      linear_combination ih
  let c : ℝ := if 0 ≤ T N then 1 else -1
  have hc (z : ℝ) : c * z ≤ |z| := by
    dsimp only [c]
    split_ifs
    · simpa using le_abs_self z
    · simpa using neg_le_abs z
  have hself : c * T N = |T N| := by
    dsimp only [c]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  let A (k : ℕ) := c * T k - B k
  have hA (k : ℕ) : A k ≤ |T k| := (sub_le_self _ (hB k)).trans (hc _)
  have hR (n : ℕ) (hn : 0 < n) : R A n n ≤ 0 := by
    have he : R A n n = c * R T n n - R B n n := by
      dsimp only [R]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [A]
      ring
    rw [he]
    exact sub_nonpos.mpr ((hc _).trans ((hrow n hn).trans (barrier n hn)))
  by_contra! hv
  have hp : 0 < A N := by
    dsimp only [A]
    rw [hself]
    exact sub_pos.mpr hv
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hT (A N / 2) (by linarith)
  have down : ∀ d : ℕ, ∀ m : ℕ, K - m = d → 0 < m → A m ≤ A N / 2 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro m hmd hm
      by_cases hkm : K ≤ m
      · have hb : |T m| < A N / 2 := by
          simpa only [Real.dist_eq, sub_zero] using hK m hkm
        exact (hA m).trans hb.le
      · have later (l : ℕ) (hl : m < l) : A l ≤ A N / 2 :=
          ih (K-l) (by omega) l rfl (by omega)
        have hmul : w m 0 * (A m - A N / 2) ≤ 0 := by
          rw [abel A (A N / 2) m m]
          apply add_nonpos
          · apply add_nonpos (hR m hm)
            exact Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos
              (sub_nonneg.mpr (wt m j hm).2) (sub_nonpos.mpr (later (m+j+1) (by omega))))
          · exact mul_nonpos_of_nonneg_of_nonpos (wt m m hm).1.le
              (sub_nonpos.mpr (later (m+m) (by omega)))
        by_contra! h
        exact (not_lt_of_ge hmul) (mul_pos (wt m 0 hm).1 (sub_pos.mpr h))
  linarith only [down (K-N) N rfl hN, hp]
```
