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

theorem tsum_le_prefix_tail {f g : ℕ → ℝ} {N : ℕ}
    (hf : ∀ k, 0 ≤ f k) (hg : ∀ k, 0 ≤ g k)
    (ht : ∀ k, f (N + k) ≤ g k - g (k+1)) :
    ∑' k, f k ≤ (∑ k ∈ Finset.range N, f k) + g 0 := by
  apply Real.tsum_le_of_sum_le hf
  intro s
  let m := s.sup id + 1
  have hsub : s ⊆ Finset.range (N + m) := by
    intro k hk
    have h : k ≤ s.sup id := Finset.le_sup (f := id) hk
    apply Finset.mem_range.mpr
    dsimp [m]
    omega
  calc
    _ ≤ ∑ k ∈ Finset.range (N + m), f k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hf k)
    _ = _ := Finset.sum_range_add f N m
    _ ≤ (∑ k ∈ Finset.range N, f k) + ∑ k ∈ Finset.range m, (g k - g (k+1)) :=
      add_le_add_left (Finset.sum_le_sum fun k _ => ht k) _
    _ ≤ _ := by
      rw [Finset.sum_range_sub']
      exact add_le_add_left (sub_le_self _ (hg m)) _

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

set_option maxHeartbeats 0 in
theorem digamma_series_certificate {y : ℝ} (hy : |y| ≤ 13) :
    -Real.eulerMascheroniConstant +
      ∑' k : ℕ, y^2 / (((k : ℝ) + 1) * (((k : ℝ) + 1)^2 + y^2)) < 259 / 100 := by
  let f (k : ℕ) := y^2 / (((k : ℝ) + 1) * (((k : ℝ) + 1)^2 + y^2))
  let a (k : ℕ) := 169 / (((k : ℝ) + 1) * (((k : ℝ) + 1)^2 + 169))
  let g (k : ℕ) := 169 / (2 * ((k : ℝ) + 32)^2)
  have hfa (k : ℕ) : f k ≤ a k := digamma_summand_le hy (by positivity)
  have ht (k : ℕ) : a (32+k) ≤ g k - g (k+1) := by
    dsimp [a, g]
    push_cast
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity
  have hs := tsum_le_prefix_tail (N := 32) (f := f) (g := g)
    (fun k => by dsimp [f]; positivity) (fun k => by dsimp [g]; positivity)
    (fun k => (hfa _).trans (ht k))
  change -Real.eulerMascheroniConstant + ∑' k, f k < _
  calc
    _ ≤ -(9/16 : ℝ) + ((∑ k ∈ Finset.range 32, a k) + g 0) :=
      add_le_add (neg_le_neg gamma_lower_certificate.le)
        (hs.trans (add_le_add_right (Finset.sum_le_sum fun k _ => hfa k) _))
    _ < _ := by
      rw [← add_assoc]
      exact digamma_endpoint_certificate

theorem log_upper_by_power (n b : ℕ) (hn : 0 < n) :
    (b : ℝ) * Real.log n ≤ (((n ^ b).log2 + 1 : ℕ) : ℝ) * (694 / 1000) := by
  have hn' : n^b < 2^((n^b).log2 + 1) := Nat.lt_log2_self
  have hp : (n : ℝ)^b < (2 : ℝ)^((n^b).log2 + 1) := by exact_mod_cast hn'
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

theorem log_tail_step {x : ℝ} (hx : 1024 ≤ x) :
    Real.log (x+1) / (x+1)^2 ≤
      (Real.log x + 1)/x - (Real.log (x+1) + 1)/(x+1) := by
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x+1 := by linarith
  have hlog : 1 ≤ Real.log x := calc
    (1:ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    _ = Real.log ((2:ℝ)^2) := by rw [Real.log_pow]; norm_num
    _ ≤ _ := Real.log_le_log (by norm_num) (by linarith)
  have hd : (Real.log (x+1) - Real.log x) * x ≤ 1 := by
    apply (le_div_iff₀ hx₀).mp
    rw [← Real.log_div hx₁.ne' hx₀.ne']
    calc
      _ ≤ _ := Real.log_le_sub_one_of_pos (div_pos hx₁ hx₀)
      _ = _ := by field_simp; ring
  have hd' := mul_le_mul_of_nonneg_right hd (show 0 ≤ x+2 by linarith)
  have hw : Real.log (x+1)*x ≤
      ((Real.log x+1)*(x+1) - x*(Real.log (x+1)+1))*(x+1) := by
    nlinarith only [hd', hlog]
  rw [div_sub_div _ _ hx₀.ne' hx₁.ne']
  apply (div_le_div_iff₀ (by positivity) (mul_pos hx₀ hx₁)).2
  nlinarith only [mul_le_mul_of_nonneg_right hw hx₁.le]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem mangoldt_series_certificate :
    (∑' k : ℕ, ArithmeticFunction.vonMangoldt (k+1) / ((k:ℝ)+1)^2) < 58/100 := by
  let f (k : ℕ) := ArithmeticFunction.vonMangoldt (k+1) / ((k:ℝ)+1)^2
  let g (k : ℕ) := (Real.log ((k:ℝ)+1024)+1) / ((k:ℝ)+1024)
  have ht (k : ℕ) : f (1024+k) ≤ g k - g (k+1) := by
    have hv := ArithmeticFunction.vonMangoldt_le_log (n := 1024+k+1)
    have hh := log_tail_step (x := (k:ℝ)+1024) (by linarith [Nat.cast_nonneg k])
    dsimp only [f, g]
    push_cast at hv ⊢
    calc
      _ ≤ Real.log ((1024:ℝ)+k+1) / ((1024:ℝ)+k+1)^2 :=
        div_le_div_of_nonneg_right hv (sq_nonneg _)
      _ ≤ _ := by simpa only [add_comm, add_assoc, add_left_comm] using hh
  have hs := tsum_le_prefix_tail (N := 1024) (f := f) (g := g)
    (fun k => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _))
    (fun k => by
      dsimp only [g]
      exact div_nonneg (by linarith [Real.log_nonneg (show 1 ≤ (k:ℝ)+1024 by
        linarith [Nat.cast_nonneg k])]) (by positivity)) ht
  have hp (k : ℕ) : f k ≤ (mangoldtMajorant (k+1) : ℝ) := by
    simpa only [f, Nat.cast_add, Nat.cast_one] using mangoldt_term_le (k+1)
  have hg : g 0 ≤ (10*(694/1000)+1)/1024 := by
    have hl : Real.log 1024 = 10 * Real.log 2 := by
      calc
        Real.log 1024 = Real.log ((2:ℝ)^10) := by norm_num
        _ = _ := by rw [Real.log_pow]; norm_num
    simp only [g, Nat.cast_zero, zero_add, hl]
    linarith [Real.log_two_lt_d9]
  have hc : (∑ k ∈ Finset.range 1024, (mangoldtMajorant (k+1) : ℝ)) +
      (10*(694/1000)+1)/1024 < 58/100 := by exact_mod_cast mangoldt_rational_certificate
  exact lt_of_le_of_lt (hs.trans (add_le_add (Finset.sum_le_sum fun k _ => hp k) hg)) hc

end PoissonBand

#find LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) _
#find ‖LSeries.term _ _ _‖ = _
#check Summable.tsum_eq_zero_add
#check norm_tsum_le_tsum_norm
#check Summable.norm
#check Complex.norm_cpow_eq_rpow_re_of_pos
```
