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
      add_le_add le_rfl (Finset.sum_le_sum fun k _ => ht k)
    _ ≤ _ := by
      rw [Finset.sum_range_sub']
      exact add_le_add le_rfl (sub_le_self _ (hg m))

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
        (hs.trans (add_le_add (Finset.sum_le_sum fun k _ => hfa k) le_rfl))
    _ < _ := by
      rw [← add_assoc]
      simpa only [a, g, Nat.cast_zero, zero_add] using digamma_endpoint_certificate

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

private theorem cast_endpoint (s : Finset ℕ) (a : ℕ → ℚ)
    (h : (∑ k ∈ s, a k) + (10*(694/1000)+1)/1024 < 58/100) :
    (∑ k ∈ s, (a k : ℝ)) + (10*(694/1000)+1)/1024 < 58/100 := by
  have transfer {x y : ℚ} (hlt : x < y) : (x : ℝ) < (y : ℝ) := by exact_mod_cast hlt
  have hsum : ((↑(∑ k ∈ s, a k)) : ℝ) = ∑ k ∈ s, (a k : ℝ) := by
    clear h
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih => simp [Finset.sum_insert hk, ih]
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, hsum]
    using transfer h

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
theorem mangoldt_series_certificate :
    (∑' k : ℕ, ArithmeticFunction.vonMangoldt (k+1) / ((k:ℝ)+1)^2) < 58/100 := by
  let f (k : ℕ) := ArithmeticFunction.vonMangoldt (k+1) / ((k:ℝ)+1)^2
  let g (k : ℕ) := (Real.log ((k:ℝ)+1024)+1) / ((k:ℝ)+1024)
  have ht (k : ℕ) : f (1024+k) ≤ g k - g (k+1) := by
    have hv := ArithmeticFunction.vonMangoldt_le_log (n := 1024+k+1)
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hh := log_tail_step (x := (k:ℝ)+1024) (by linarith only [hk])
    dsimp only [f, g]
    push_cast at hv ⊢
    calc
      _ ≤ Real.log ((1024:ℝ)+k+1) / ((1024:ℝ)+k+1)^2 :=
        div_le_div_of_nonneg_right hv (sq_nonneg _)
      _ ≤ _ := by simpa only [add_comm, add_assoc, add_left_comm] using hh
  have hg₀ (k : ℕ) : 0 ≤ g k := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    have hl := Real.log_nonneg (show 1 ≤ (k:ℝ)+1024 by linarith only [hk])
    exact div_nonneg (add_nonneg hl zero_le_one) (by positivity : 0 ≤ (k:ℝ)+1024)
  have hs := tsum_le_prefix_tail (N := 1024) (f := f) (g := g)
    (fun k => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)) hg₀ ht
  have hp (k : ℕ) : f k ≤ (mangoldtMajorant (k+1) : ℝ) := by
    simpa only [f, Nat.cast_add, Nat.cast_one] using mangoldt_term_le (k+1)
  have hg : g 0 ≤ (10*(694/1000)+1)/1024 := by
    have hl : Real.log 1024 = 10 * Real.log 2 := by
      calc
        Real.log 1024 = Real.log ((2:ℝ)^10) := by norm_num
        _ = _ := by rw [Real.log_pow]; norm_num
    simp only [g, Nat.cast_zero, zero_add, hl]
    linarith [Real.log_two_lt_d9]
  have hprefix : (∑ k ∈ Finset.range 1024, f k) ≤
      ∑ k ∈ Finset.range 1024, (mangoldtMajorant (k+1) : ℝ) :=
    Finset.sum_le_sum fun k _ => hp k
  exact (hs.trans (add_le_add hprefix hg)).trans_lt
    (cast_endpoint (Finset.range 1024) (fun k => mangoldtMajorant (k+1))
      mangoldt_rational_certificate)

theorem zeta_log_deriv_bound {s : ℂ} (hs : s.re = 2) :
    ‖deriv riemannZeta s / riemannZeta s‖ < 58/100 := by
  let a : ℕ → ℂ := fun n => ↑(ArithmeticFunction.vonMangoldt n)
  have hσ : 1 < s.re := by rw [hs]; norm_num
  have hsum : Summable (LSeries.term a s) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσ
  have heq : LSeries a s = -deriv riemannZeta s / riemannZeta s :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ
  have hpow (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := by
    exact Real.rpow_natCast x 2
  have hterm (k : ℕ) : ‖LSeries.term a s (k+1)‖ =
      ArithmeticFunction.vonMangoldt (k+1) / ((k:ℝ)+1)^2 := by
    rw [LSeries.norm_term_eq, if_neg (Nat.succ_ne_zero k), hs, hpow]
    simp [a, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have hzero : ‖LSeries.term a s 0‖ = 0 := by simp [LSeries.norm_term_eq]
  calc
    ‖deriv riemannZeta s / riemannZeta s‖ = ‖LSeries a s‖ := by
      rw [heq, neg_div, norm_neg]
    _ ≤ ∑' n, ‖LSeries.term a s n‖ := norm_tsum_le_tsum_norm hsum.norm
    _ = ∑' k : ℕ, ArithmeticFunction.vonMangoldt (k+1) / ((k:ℝ)+1)^2 := by
      rw [hsum.norm.tsum_eq_zero_add, hzero, zero_add]
      exact tsum_congr hterm
    _ < _ := mangoldt_series_certificate

theorem band_expression_bound {s : ℂ} (hs : s.re = 2) {t : ℝ}
    (ht : 14 ≤ t) (hT : t ≤ 26) :
    2/(4+t^2) + 1/(1+t^2) + (deriv riemannZeta s / riemannZeta s).re +
      (-Real.eulerMascheroniConstant + ∑' k : ℕ,
        (t/2)^2 / (((k:ℝ)+1) * (((k:ℝ)+1)^2 + (t/2)^2))) / 2 -
      Real.log Real.pi / 2 < 4/3 := by
  have ht₂ : (196 : ℝ) ≤ t^2 := by nlinarith only [sq_nonneg (t-14), ht]
  have hpol : 2/(4+t^2) + 1/(1+t^2) ≤ (3:ℝ)/196 := by
    calc
      _ ≤ 2/(196:ℝ) + 1/196 := add_le_add
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [ht₂]))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [ht₂]))
      _ = _ := by norm_num
  have hy : |t/2| ≤ 13 := abs_le.mpr ⟨by linarith only [ht], by linarith only [hT]⟩
  have hz := (Complex.re_le_norm (deriv riemannZeta s / riemannZeta s)).trans_lt
    (zeta_log_deriv_bound hs)
  linarith only [hpol, hz, digamma_series_certificate hy, completed_endpoint_certificate]

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

end PoissonBand
```
