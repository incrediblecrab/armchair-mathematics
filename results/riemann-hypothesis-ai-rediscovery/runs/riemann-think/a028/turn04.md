```lean
open scoped BigOperators

set_option maxHeartbeats 800000 in
theorem dyadic_mean_square_of_signed_window_pairs
    (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1)
    (hpairs : ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 ≤ A ∧ ∀ j : ℕ,
      (∑ n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j),
        ∑ l ∈ Finset.range n, a (n + 1 + l) *
          (∑ k ∈ Finset.range l, a (n + 1 + k))) ≤
        A * ((2 : ℝ) ^ j) ^ (2 + δ)) :
    DyadicMeanSquare (fun n => ∑ k ∈ Finset.range (n + 1), a k) := by
  let M (n : ℕ) := ∑ k ∈ Finset.range (n + 1), a k
  let W (n : ℕ) := ∑ k ∈ Finset.range n, a (n + 1 + k)
  let C (n : ℕ) := ∑ l ∈ Finset.range n, a (n + 1 + l) *
    (∑ k ∈ Finset.range l, a (n + 1 + k))
  let B (X : ℕ) := ∑ n ∈ Finset.Ico X (2 * X), (M n) ^ 2
  have ha₂ (n : ℕ) : (a n) ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using
      pow_le_pow_left₀ (abs_nonneg (a n)) (ha n) 2
  have square_sum (g : ℕ → ℝ) (N : ℕ) :
      (∑ k ∈ Finset.range N, g k) ^ 2 =
        (∑ k ∈ Finset.range N, (g k) ^ 2) +
        2 * ∑ l ∈ Finset.range N, g l * (∑ k ∈ Finset.range l, g k) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ g N,
        Finset.sum_range_succ (fun k => (g k) ^ 2) N,
        Finset.sum_range_succ (fun l => g l * (∑ k ∈ Finset.range l, g k)) N]
      linear_combination ih
  have window (n : ℕ) : (W n) ^ 2 ≤ (n : ℝ) + 2 * C n := by
    have hd : (∑ k ∈ Finset.range n, (a (n + 1 + k)) ^ 2) ≤ (n : ℝ) := by
      simpa using Finset.sum_le_sum
        (fun k (_ : k ∈ Finset.range n) => ha₂ (n + 1 + k))
    exact (square_sum (fun k => a (n + 1 + k)) n).le.trans
      (add_le_add_right hd _)
  have evenM (n : ℕ) : M (2 * n) = M n + W n := by
    dsimp only [M, W]
    rw [show 2 * n + 1 = (n + 1) + n by omega, Finset.sum_range_add]
  have oddM (n : ℕ) : M (2 * n + 1) = M (2 * n) + a (2 * n + 1) :=
    Finset.sum_range_succ a (2 * n + 1)
  have pair_bound (n : ℕ) :
      (M (2 * n)) ^ 2 + (M (2 * n + 1)) ^ 2 ≤
        3 * (M n) ^ 2 + 18 * C n + 9 * (n : ℝ) + 6 := by
    simp only [oddM n, evenM n]
    linarith only [window n, ha₂ (2 * n + 1), sq_nonneg (M n - 2 * W n),
      sq_nonneg (M n - 2 * (W n + a (2 * n + 1))),
      sq_nonneg (W n - a (2 * n + 1))]
  have pair_range (g : ℕ → ℝ) (N : ℕ) :
      (∑ k ∈ Finset.range (2 * N), g k) =
        ∑ n ∈ Finset.range N, (g (2 * n) + g (2 * n + 1)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * N.succ = (2 * N + 1) + 1 by omega,
        Finset.sum_range_succ g (2 * N + 1), Finset.sum_range_succ g (2 * N),
        ih, Finset.sum_range_succ (fun n => g (2 * n) + g (2 * n + 1)) N]
      ring
  have double_shell (g : ℕ → ℝ) (X : ℕ) :
      (∑ n ∈ Finset.Ico (2 * X) (2 * (2 * X)), g n) =
        ∑ n ∈ Finset.Ico X (2 * X), (g (2 * n) + g (2 * n + 1)) := by
    have h₁ := Finset.sum_range_add_sum_Ico g (show 2 * X ≤ 2 * (2 * X) by omega)
    have h₂ := Finset.sum_range_add_sum_Ico (fun n => g (2 * n) + g (2 * n + 1))
      (show X ≤ 2 * X by omega)
    rw [pair_range g (2 * X), pair_range g X] at h₁
    linarith only [h₁, h₂]
  have recur (X : ℕ) (hX : 1 ≤ X) :
      B (2 * X) ≤ 3 * B X + 18 * (∑ n ∈ Finset.Ico X (2 * X), C n) +
        24 * (X : ℝ) ^ 2 := by
    let S := Finset.Ico X (2 * X)
    have cardS : S.card = X := by
      change (Finset.Ico X (2 * X)).card = X
      rw [Nat.card_Ico]
      omega
    have bound (n : ℕ) (hn : n ∈ S) :
        (M (2 * n)) ^ 2 + (M (2 * n + 1)) ^ 2 ≤
          3 * (M n) ^ 2 + 18 * C n + 24 * (X : ℝ) := by
      have hn' : n ≤ 2 * X := (Finset.mem_Ico.mp hn).2.le
      have hnR : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn'
      have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX
      linarith only [pair_bound n, hnR, hXR]
    calc
      B (2 * X) = ∑ n ∈ S, ((M (2 * n)) ^ 2 + (M (2 * n + 1)) ^ 2) :=
        double_shell (fun k => (M k) ^ 2) X
      _ ≤ ∑ n ∈ S, (3 * (M n) ^ 2 + 18 * C n + 24 * (X : ℝ)) :=
        Finset.sum_le_sum bound
      _ = _ := by
        change _ = 3 * (∑ n ∈ S, (M n) ^ 2) + 18 * (∑ n ∈ S, C n) +
          24 * (X : ℝ) ^ 2
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          cardS, nsmul_eq_mul]
        ring
  intro δ hδ
  obtain ⟨A, hA, hcor⟩ := hpairs δ hδ
  let K := max (B 1) (24 + 18 * A)
  have hKA : 24 + 18 * A ≤ K := le_max_right _ _
  have hK : 0 ≤ K := by linarith only [hA, hKA]
  have growth : (4 : ℝ) ≤ (2 : ℝ) ^ (2 + δ) := calc
    4 = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have energy (j : ℕ) : B (2 ^ j) ≤ K * ((2 : ℝ) ^ j) ^ (2 + δ) := by
    induction j with
    | zero => simpa [K] using (le_max_left (B 1) (24 + 18 * A))
    | succ j ih =>
      let X : ℕ := 2 ^ j
      let R : ℝ := ((2 : ℝ) ^ j) ^ (2 + δ)
      have hX : 1 ≤ X := one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ))
      have hR : 0 ≤ R := Real.rpow_nonneg (by positivity) _
      have hX₂ : (X : ℝ) ^ 2 ≤ R := calc
        (X : ℝ) ^ 2 = ((2 : ℝ) ^ j) ^ (2 : ℝ) := by norm_num [X]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (show (2 : ℝ) ≤ 2 + δ by linarith)
      have hc : (∑ n ∈ Finset.Ico X (2 * X), C n) ≤ A * R := hcor j
      change B X ≤ K * R at ih
      have step : B (2 * X) ≤ 4 * (K * R) := by
        linarith only [recur X hX, ih, hc, hX₂, mul_le_mul_of_nonneg_right hKA hR]
      have hpow : ((2 : ℝ) ^ j.succ) ^ (2 + δ) = R * (2 : ℝ) ^ (2 + δ) := by
        rw [pow_succ, Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ) ^ j)
          (by norm_num : 0 ≤ (2 : ℝ))]
      have hidx : (2 : ℕ) ^ j.succ = 2 * X := by
        dsimp only [X]
        rw [pow_succ, Nat.mul_comm]
      rw [hidx, hpow]
      linarith only [step, mul_le_mul_of_nonneg_left growth (mul_nonneg hK hR)]
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_⟩
  intro j
  rw [Real.sq_sqrt hK]
  exact energy j
```
