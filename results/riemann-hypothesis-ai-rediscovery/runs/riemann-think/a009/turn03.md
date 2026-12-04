```lean
open scoped BigOperators

set_option maxHeartbeats 2000000 in
theorem P_of_finite_reciprocal_defect_samples
    (c : ℕ → ℝ) (b : ℕ → ℂ) (hc : ∀ k, 0 ≤ c k) (hc0 : c 0 = 1)
    (hX : ∀ w : ℂ, ‖w‖ < 1 →
      HasSum (fun k : ℕ => (c k : ℂ) * w ^ k) (liXiPull w))
    (hinv : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), b j * (c (n - j) : ℂ)) =
      if n = 0 then 1 else 0)
    (hcert : ∀ t : ℝ, 0 ≤ t → t < 1 → ∃ (R : ℝ) (N : ℕ), t < R ∧ R < 1 ∧
      (t / R) ^ (N + 1) * (liXiPull (R : ℂ)).re *
        (1 + (liXiPull (R : ℂ)).re *
          ∑ j ∈ Finset.range (N + 1), (‖b j‖ - (b j).re) * R ^ j) < 1) : P := by
  apply P_iff_right_half_strip.mpr
  intro s hl hu hz
  have hs : s ≠ 0 := by rintro rfl; norm_num at hl
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hu
  let w := 1 - s⁻¹
  have hw : ‖w‖ < 1 := by
    rw [show w = (s - 1) / s by dsimp [w]; field_simp [hs],
      norm_div, div_lt_one (norm_pos_iff.mpr hs)]
    by_contra! hle
    have hsq := pow_le_pow_left₀ (norm_nonneg s) hle 2
    rw [Complex.sq_norm, Complex.sq_norm] at hsq
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero] at hsq
    nlinarith
  have hwz : liXiPull w = 0 := by
    change cayleyFilledXi ((1 - w)⁻¹) = 0
    rw [show (1 - w)⁻¹ = s by simp [w]]
    exact (cayleyFilledXi_eq_zero_iff hl h1).mpr hz
  obtain ⟨R, N, htR, hR1, htest⟩ := hcert ‖w‖ (norm_nonneg w) hw
  have hR : 0 < R := (norm_nonneg w).trans_lt htR
  let V := (liXiPull (R : ℂ)).re
  let q := ‖w‖ / R
  have hq : 0 ≤ q := div_nonneg (norm_nonneg _) hR.le
  let A (k : ℕ) := c k * R ^ k
  have ha (k : ℕ) : 0 ≤ A k := mul_nonneg (hc k) (pow_nonneg hR.le k)
  have hcx := hX (R : ℂ) (by simpa [Real.norm_eq_abs, abs_of_pos hR] using hR1)
  have hsum : HasSum A V := by
    have hm : HasSum (fun k : ℕ => ((c k : ℂ) * (R : ℂ) ^ k).re) V := by
      first
      | exact Complex.reCLM.hasSum hcx
      | exact hcx.re
      | exact?
    simpa only [A, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] using hm
  have hV : 0 ≤ V := by rw [← hsum.tsum_eq]; exact tsum_nonneg ha
  let U (v : ℂ) (k : ℕ) := (c k : ℂ) * v ^ k
  let B (v : ℂ) (j : ℕ) := b j * v ^ j
  let S (v : ℂ) (m : ℕ) := ∑ k ∈ Finset.range m, U v k
  have diag (v : ℂ) (n : ℕ) :
      (∑ j ∈ Finset.range (n + 1), B v j * U v (n - j)) =
        if n = 0 then 1 else 0 := by
    calc
      _ = (∑ j ∈ Finset.range (n + 1), b j * (c (n - j) : ℂ)) * v ^ n := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        calc
          _ = (b j * (c (n - j) : ℂ)) * (v ^ j * v ^ (n - j)) := by
            dsimp [B, U]; ring
          _ = _ := by rw [← pow_add, show j + (n - j) = n by omega]
      _ = _ := by rw [hinv]; by_cases h : n = 0 <;> simp [h]
  have acc (v : ℂ) (n : ℕ) :
      (∑ j ∈ Finset.range (n + 1), B v j * S v (n + 1 - j)) =
        (∑ j ∈ Finset.range n, B v j * S v (n - j)) + (if n = 0 then 1 else 0) := by
    have he : (∑ j ∈ Finset.range (n + 1), B v j * S v (n + 1 - j)) =
        ∑ j ∈ Finset.range (n + 1), (B v j * S v (n - j) + B v j * U v (n - j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show n + 1 - j = n - j + 1 by omega,
        show S v (n - j + 1) = S v (n - j) + U v (n - j) from
          Finset.sum_range_succ (U v) _, mul_add]
    have hend : (∑ j ∈ Finset.range (n + 1), B v j * S v (n - j)) =
        ∑ j ∈ Finset.range n, B v j * S v (n - j) := by
      rw [Finset.sum_range_succ]
      simp [S]
    rw [he, Finset.sum_add_distrib, hend, diag]
  have pref (v : ℂ) (n : ℕ) :
      (∑ j ∈ Finset.range (n + 1), B v j * S v (n + 1 - j)) = 1 := by
    induction n with
    | zero => rw [acc v 0]; simp
    | succ n ih => rw [acc v (n + 1), ih]; simp
  let a (m : ℕ) := ∑ k ∈ Finset.range m, A k
  have ha0 (m : ℕ) : 0 ≤ a m := Finset.sum_nonneg (fun k _ => ha k)
  have ha1 (m : ℕ) (hm : 0 < m) : 1 ≤ a m := by
    have h := Finset.single_le_sum (fun k (_ : k ∈ Finset.range m) => ha k)
      (Finset.mem_range.mpr hm)
    simpa [a, A, hc0] using h
  have haV (m : ℕ) : a m ≤ V := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum _ (fun k _ => ha k)
  have tail (m : ℕ) : ‖S w m‖ ≤ q ^ m * V := by
    have ht := cayley_tail_bound c hc hR htR.le (w := w) le_rfl hsum.summable m
    rw [(hX w hw).tsum_eq, hwz, zero_sub, norm_neg] at ht
    change ‖S w m‖ ≤ q ^ m * ((∑' k, A k) - a m) at ht
    rw [hsum.tsum_eq] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (sub_le_self V (ha0 m)) (pow_nonneg hq m))
  have lower : (1 : ℝ) ≤ q ^ (N + 1) * V *
      ∑ j ∈ Finset.range (N + 1), ‖b j‖ * R ^ j := by
    calc
      (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖∑ j ∈ Finset.range (N + 1), B w j * S w (N + 1 - j)‖ := by rw [pref]
      _ ≤ ∑ j ∈ Finset.range (N + 1), ‖B w j * S w (N + 1 - j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (N + 1), (q ^ (N + 1) * V) * (‖b j‖ * R ^ j) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hsplit : j + (N + 1 - j) = N + 1 := by omega
        have hp : ‖w‖ ^ j * q ^ (N + 1 - j) = q ^ (N + 1) * R ^ j := by
          calc
            _ = (q ^ j * R ^ j) * q ^ (N + 1 - j) := by
              rw [← mul_pow, show q * R = ‖w‖ from div_mul_cancel₀ _ hR.ne']
            _ = (q ^ j * q ^ (N + 1 - j)) * R ^ j := by ring
            _ = _ := by rw [← pow_add, hsplit]
        simp only [B, norm_mul, norm_pow]
        calc
          _ ≤ (‖b j‖ * ‖w‖ ^ j) * (q ^ (N + 1 - j) * V) :=
            mul_le_mul_of_nonneg_left (tail _) (by positivity)
          _ = (‖b j‖ * V) * (‖w‖ ^ j * q ^ (N + 1 - j)) := by ring
          _ = _ := by rw [hp]; ring
      _ = _ := by rw [Finset.mul_sum]
  have hcast (m : ℕ) : S (R : ℂ) m = (a m : ℂ) := by
    dsimp only [S, a, U, A]
    push_cast <;> rfl
  have hreal (j m : ℕ) : (B (R : ℂ) j * S (R : ℂ) m).re =
      (b j).re * R ^ j * a m := by
    simp only [B, hcast, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  have upper : (∑ j ∈ Finset.range (N + 1), ‖b j‖ * R ^ j) ≤
      1 + V * ∑ j ∈ Finset.range (N + 1), (‖b j‖ - (b j).re) * R ^ j := by
    have hp := congrArg Complex.re (pref (R : ℂ) N)
    simp only [Complex.re_sum, hreal, Complex.one_re] at hp
    rw [← hp, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hpos := ha1 (N + 1 - j) (by omega)
    have hdef := mul_nonneg (sub_nonneg.mpr (Complex.re_le_norm (b j))) (pow_nonneg hR.le j)
    calc
      ‖b j‖ * R ^ j ≤ ‖b j‖ * R ^ j * a (N + 1 - j) :=
        le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)) hpos
      _ = (b j).re * R ^ j * a (N + 1 - j) +
          a (N + 1 - j) * ((‖b j‖ - (b j).re) * R ^ j) := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (haV _) hdef)
  exact (not_lt_of_ge (lower.trans
    (mul_le_mul_of_nonneg_left upper (mul_nonneg (pow_nonneg hq _) hV)))) htest
```
