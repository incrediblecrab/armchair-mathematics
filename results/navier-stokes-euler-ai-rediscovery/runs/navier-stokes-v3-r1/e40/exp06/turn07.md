```lean
open scoped BigOperators

theorem response_shell_step {a r : ℝ} (ha : 1 ≤ a) (hr : 1 ≤ r) :
    (24*r^2+2)/(a^2+r^2)^2 ≤ 39*(1/(a+r-1) - 1/(a+r)) := by
  have ha₀ : 0 < a := by linarith
  have hr₀ : 0 < r := by linarith
  have hp : 0 < a+r := by linarith
  have hm : 0 < a+r-1 := by linarith
  have hs : 24*r^2+2 ≤ 26*r^2 := by nlinarith [sq_nonneg (r-1)]
  have hk : r*(a+r) ≤ (11/9)*(a^2+r^2) := by
    nlinarith [sq_nonneg (4*r-9*a), sq_nonneg a]
  have hk₂ := mul_self_le_mul_self (show 0 ≤ r*(a+r) by positivity) hk
  calc
    _ ≤ 39/(a+r)^2 := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      calc
        (24*r^2+2)*(a+r)^2 ≤ (26*r^2)*(a+r)^2 :=
          mul_le_mul_of_nonneg_right hs (sq_nonneg _)
        _ = 26*((r*(a+r))*(r*(a+r))) := by ring
        _ ≤ 26*(((11/9)*(a^2+r^2))*((11/9)*(a^2+r^2))) :=
          mul_le_mul_of_nonneg_left hk₂ (by norm_num)
        _ ≤ 39*(a^2+r^2)^2 := by nlinarith only [sq_nonneg (a^2+r^2)]
    _ ≤ 39/((a+r-1)*(a+r)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hm hp)
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by linarith) hp.le
    _ = _ := by field_simp [hm.ne', hp.ne'] <;> ring

theorem response_shell_sum {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    ∑ j ∈ Finset.range n, (24*((j:ℝ)+1)^2+2)/(a^2+((j:ℝ)+1)^2)^2 ≤
      39*(1/a - 1/(a+n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    have h := response_shell_step ha (show 1 ≤ (n:ℝ)+1 by linarith)
    rw [show a+((n:ℝ)+1)-1 = a+n by ring] at h
    linarith only [ih, h]

theorem response_time_frequency_balance {L H U : ℝ} (hL : 0 < L) (hH : L ≤ H)
    (h : ∀ a : ℝ, 1 ≤ a → U^4 ≤ (a^2*L^2 + H^2)^2*(40/a)) :
    U^4 ≤ 160*H^3*L := by
  have hp : 0 < H := lt_of_lt_of_le hL hH
  calc
    _ ≤ _ := h (H/L) ((le_div_iff₀ hL).2 (by simpa using hH))
    _ = _ := by field_simp [hL.ne', hp.ne'] <;> ring
```
