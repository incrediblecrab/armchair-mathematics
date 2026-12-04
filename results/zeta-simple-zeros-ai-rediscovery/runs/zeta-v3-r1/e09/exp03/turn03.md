```lean
namespace PoissonBand

theorem reflected_pair_lower {β : ℝ} (h₀ : 0 < β) (h₁ : β < 1) :
    (4 : ℝ) / 3 ≤ 1 / (2 - β) + 1 / (1 + β) := by
  have ha : 0 < 2 - β := by linarith
  have hb : 0 < 1 + β := by linarith
  rw [div_add_div _ _ ha.ne' hb.ne']
  apply (div_le_div_iff₀ (by norm_num) (mul_pos ha hb)).2
  nlinarith [sq_nonneg (2 * β - 1)]

theorem completed_endpoint_certificate :
    3 / 196 + 58 / 100 + (259 / 100) / 2 - Real.log Real.pi / 2 < 4 / 3 := by
  have hp : (2 : ℝ)^13 < Real.pi^8 := calc
    _ < (3.14 : ℝ)^8 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 8
  have hl := Real.log_lt_log (by positivity) hp
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  linarith [Real.log_two_gt_d9]

theorem digamma_summand_le {y n : ℝ} (hy : |y| ≤ 13) (hn : 0 < n) :
    y^2 / (n * (n^2 + y^2)) ≤ 169 / (n * (n^2 + 169)) := by
  have hy₂ : y^2 ≤ 169 := by
    have := mul_self_le_mul_self (abs_nonneg y) hy
    nlinarith [sq_abs y]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_nonneg (sub_nonneg.mpr hy₂) (pow_nonneg hn.le 3)]

set_option maxHeartbeats 0 in
theorem digamma_endpoint_certificate :
    -(9 / 16 : ℝ) +
      (∑ k ∈ Finset.range 32,
        169 / (((k : ℝ) + 1) * (((k : ℝ) + 1)^2 + 169))) +
      169 / (2 * 32^2) < 259 / 100 := by
  norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 0 in
theorem gamma_lower_certificate : (9 / 16 : ℝ) < Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 63
  have hlog : Real.log 64 = 6 * Real.log 2 := by
    calc
      Real.log 64 = Real.log ((2 : ℝ)^6) := by norm_num
      _ = _ := by rw [Real.log_pow]; norm_num
  unfold Real.eulerMascheroniSeq at h
  norm_num [harmonic, Finset.sum_range_succ] at h
  linarith [Real.log_two_lt_d9]

theorem digamma_series_certificate {y : ℝ} (hy : |y| ≤ 13) :
    -Real.eulerMascheroniConstant +
      ∑' k : ℕ, y^2 / (((k : ℝ) + 1) * (((k : ℝ) + 1)^2 + y^2)) < 259 / 100 := by
  let f (k : ℕ) := y^2 / (((k : ℝ) + 1) * (((k : ℝ) + 1)^2 + y^2))
  let a (k : ℕ) := 169 / (((k : ℝ) + 1) * (((k : ℝ) + 1)^2 + 169))
  let g (k : ℕ) := 169 / (2 * ((k : ℝ) + 32)^2)
  have hfa (k : ℕ) : f k ≤ a k := digamma_summand_le hy (by positivity)
  have htail (k : ℕ) : a (32 + k) ≤ g k - g (k+1) := by
    dsimp [a, g]
    push_cast
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity
  have hsum : ∑' k, f k ≤ (∑ k ∈ Finset.range 32, a k) + g 0 := by
    apply Real.tsum_le_of_sum_le
    · intro k
      dsimp [f]
      positivity
    · intro s
      let m := s.sup id + 1
      have hsub : s ⊆ Finset.range (32 + m) := by
        intro k hk
        have h : k ≤ s.sup id := Finset.le_sup (f := id) hk
        apply Finset.mem_range.mpr
        dsimp [m]
        omega
      calc
        _ ≤ ∑ k ∈ Finset.range (32 + m), f k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; dsimp [f]; positivity)
        _ ≤ ∑ k ∈ Finset.range (32 + m), a k := Finset.sum_le_sum fun k _ => hfa k
        _ = _ := Finset.sum_range_add a 32 m
        _ ≤ (∑ k ∈ Finset.range 32, a k) + ∑ k ∈ Finset.range m, (g k - g (k+1)) :=
          add_le_add_left (Finset.sum_le_sum fun k _ => htail k) _
        _ ≤ _ := by
          rw [Finset.sum_range_sub']
          have hg : 0 ≤ g m := by dsimp [g]; positivity
          linarith
  change -Real.eulerMascheroniConstant + ∑' k, f k < _
  have he : -(9 / 16 : ℝ) + (∑ k ∈ Finset.range 32, a k) + g 0 < 259 / 100 := by
    simpa [a, g] using digamma_endpoint_certificate
  linarith only [gamma_lower_certificate, hsum, he]

theorem log_upper_by_power (n b : ℕ) (hn : 0 < n) :
    (b : ℝ) * Real.log n ≤ (((n ^ b).log2 + 1 : ℕ) : ℝ) * (694 / 1000) := by
  have hp : (n : ℝ)^b < (2 : ℝ)^((n^b).log2 + 1) := by
    exact_mod_cast Nat.lt_log2_self (n^b)
  have hl := Real.log_lt_log (pow_pos (Nat.cast_pos.mpr hn) b) hp
  rw [Real.log_pow, Real.log_pow] at hl
  exact hl.le.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9])
    (Nat.cast_nonneg _))

def mangoldtMajorant (n : ℕ) : ℚ :=
  if IsPrimePow n then
    (((n.minFac ^ 256).log2 + 1 : ℕ) : ℚ) * (694 / 256000) / (n : ℚ)^2
  else 0

set_option maxRecDepth 4096 in
theorem mangoldt_term_le (n : ℕ) :
    ArithmeticFunction.vonMangoldt n / (n : ℝ)^2 ≤ (mangoldtMajorant n : ℝ) := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  by_cases h : IsPrimePow n
  · simp only [mangoldtMajorant, if_pos h, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_pow, Rat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hl := log_upper_by_power n.minFac 256 (Nat.minFac_pos _)
    norm_num only [Nat.cast_ofNat] at hl
    linarith only [hl]
  · simp [mangoldtMajorant, h]

def mangoldtPrefix : ℕ → ℚ
  | 0 => 0
  | n+1 => mangoldtPrefix n + mangoldtMajorant (n+1)

theorem mangoldtPrefix_eq (n : ℕ) :
    mangoldtPrefix n = ∑ k ∈ Finset.range n, mangoldtMajorant (k+1) := by
  induction n with
  | zero => simp [mangoldtPrefix]
  | succ n ih => rw [mangoldtPrefix, ih, Finset.sum_range_succ]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem mangoldt_rational_certificate :
    (∑ k ∈ Finset.range 1024, mangoldtMajorant (k+1)) +
      (10 * (694 / 1000) + 1) / 1024 < 58 / 100 := by
  rw [← mangoldtPrefix_eq]
  decide +kernel

end PoissonBand

#check LSeries.term
#check LSeriesSummable
#check LSeries
#check Finset.sum_range_add
#check Real.log_div
#check Real.log_two_gt_d9
set_option maxHeartbeats 800000 in
#find LSeries _ _ = -_ / _
```


