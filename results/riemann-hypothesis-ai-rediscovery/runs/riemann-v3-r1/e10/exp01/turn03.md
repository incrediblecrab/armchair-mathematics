```lean
namespace BinaryLeaf

noncomputable def remainder (u : ℕ → ℝ) (H : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range H, u k * max (t - ((k : ℝ) + 1)) 0

theorem hinge_step (x : ℝ) :
    2 * max (x - 1) 0 + (max (x - 1) 0)^2 ≤ (max x 0)^2 := by
  by_cases hx : x ≤ 0
  · rw [max_eq_right hx, max_eq_right (show x - 1 ≤ 0 by linarith)]
    norm_num
  · rw [max_eq_left (le_of_not_ge hx)]
    by_cases h : 0 ≤ x - 1
    · rw [max_eq_left h]
      nlinarith
    · rw [max_eq_right (le_of_not_ge h)]
      nlinarith [sq_nonneg x]

theorem remainder_envelope (u : ℕ → ℝ) (hu : ∀ k, |u k| ≤ 1) (H : ℕ) (t : ℝ) :
    2 * |remainder u H t| + (max (t - (H : ℝ)) 0)^2 ≤ (max t 0)^2 := by
  induction H with
  | zero => simp [remainder]
  | succ H ih =>
    let d := max (t - ((H : ℝ) + 1)) 0
    have hd : 0 ≤ d := le_max_right _ _
    have hstep : 2*d + d^2 ≤ (max (t - (H : ℝ)) 0)^2 := by
      simpa only [d, sub_sub] using hinge_step (t - (H : ℝ))
    have hb : |u H * d| ≤ d := by
      rw [abs_mul, abs_of_nonneg hd]
      exact mul_le_of_le_one_left hd (hu H)
    have he : remainder u (H + 1) t = remainder u H t + u H * d :=
      Finset.sum_range_succ _ _
    rw [he, Nat.cast_succ]
    change 2 * |remainder u H t + u H * d| + d^2 ≤ _
    linarith only [ih, hstep, hb, abs_add_le (remainder u H t) (u H * d)]

theorem leaf_integral (u : ℕ → ℝ) (hu : ∀ k, |u k| ≤ 1) (H : ℕ) :
    (∫ t in (0 : ℝ)..(H : ℝ), (remainder u H t)^2) ≤ (H : ℝ)^5 / 20 := by
  have hc : Continuous (remainder u H) := by
    unfold remainder
    fun_prop
  calc
    _ ≤ ∫ t in (0 : ℝ)..(H : ℝ), t^4 / 4 := by
      apply intervalIntegral.integral_mono_on (Nat.cast_nonneg H)
        ((hc.pow 2).intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun t : ℝ => t^4 / 4)).intervalIntegrable _ _)
      intro t ht
      change (remainder u H t)^2 ≤ t^4 / 4
      have h := remainder_envelope u hu H t
      rw [max_eq_left ht.1] at h
      have hle : |remainder u H t| ≤ t^2 / 2 := by
        linarith only [h, sq_nonneg (max (t - (H : ℝ)) 0)]
      calc
        _ = |remainder u H t|^2 := (sq_abs _).symm
        _ ≤ (t^2 / 2)^2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ = _ := by ring
    _ = _ := by
      rw [intervalIntegral.integral_div, integral_pow]
      norm_num <;> ring

noncomputable def hingeSum (w : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, w n * max (x - (n : ℝ)) 0

theorem leaf_subtract_affine (w : ℕ → ℝ) (l H K : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (htH : t ≤ H) :
    hingeSum w (l + 1 + H + K) ((l : ℝ) + t) -
      ((∑ n ∈ Finset.range (l + 1), w n * ((l : ℝ) - n)) +
       (∑ n ∈ Finset.range (l + 1), w n) * t) =
      remainder (fun k => w (l + 1 + k)) H t := by
  let f := fun n : ℕ => w n * max ((l : ℝ) + t - n) 0
  have ha : (∑ n ∈ Finset.range (l + 1), f n) =
      (∑ n ∈ Finset.range (l + 1), w n * ((l : ℝ) - n)) +
      (∑ n ∈ Finset.range (l + 1), w n) * t := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : n ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hh : (n : ℝ) ≤ l := by exact_mod_cast hn'
    dsimp only [f]
    rw [max_eq_left (show 0 ≤ (l : ℝ) + t - n by linarith)]
    ring
  have hb : (∑ k ∈ Finset.range H, f (l + 1 + k)) =
      remainder (fun k => w (l + 1 + k)) H t := by
    unfold remainder
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [f]
    push_cast
    rw [show (l : ℝ) + t - (l + 1 + k) = t - ((k : ℝ) + 1) by ring]
  have hc : (∑ k ∈ Finset.range K, f (l + 1 + H + k)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have he : (l : ℝ) + t - ((l + 1 + H + k : ℕ) : ℝ) ≤ 0 := by
      push_cast
      linarith only [htH, Nat.cast_nonneg (α := ℝ) k]
    simp only [f, max_eq_right he, mul_zero]
  change (∑ n ∈ Finset.range (l + 1 + H + K), f n) - _ = _
  rw [Finset.sum_range_add f (l + 1 + H) K, Finset.sum_range_add f (l + 1) H,
    ha, hb, hc]
  ring

theorem stopped_sizes (j : ℕ) :
    let H := 2 ^ (3*j/4)
    let B := 2 ^ ((j+3)/4)
    H * B = 2^j ∧ H^4 ≤ (2^j)^3 ∧ B^4 ≤ 8 * 2^j := by
  dsimp only
  constructor
  · rw [← pow_add, show 3*j/4 + (j+3)/4 = j by omega]
  constructor
  · rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [← pow_mul, show 8 * 2^j = 2^(3+j) by rw [pow_add]; norm_num]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem stopped_moebius_trial_error (j : ℕ) :
    let X : ℕ := 2^j
    let H : ℕ := 2^(3*j/4)
    let B : ℕ := 2^((j+3)/4)
    let err := ∑ i ∈ Finset.range B, ∫ t in (0 : ℝ)..(H : ℝ),
      (remainder (fun k => (ArithmeticFunction.moebius (X+i*H+1+k) : ℝ)) H t)^2
    err ≤ (X : ℝ) * (H : ℝ)^4 / 20 ∧ (X : ℝ) * (H : ℝ)^4 / 20 ≤ (X : ℝ)^4 / 20 := by
  intro X H B err
  have hsize : H * B = X ∧ H^4 ≤ X^3 ∧ B^4 ≤ 8*X := stopped_sizes j
  have hprod : (H : ℝ) * (B : ℝ) = (X : ℝ) := by exact_mod_cast hsize.1
  have hpow : (H : ℝ)^4 ≤ (X : ℝ)^3 := by exact_mod_cast hsize.2.1
  constructor
  · calc
      err ≤ ∑ _i ∈ Finset.range B, (H : ℝ)^5 / 20 := by
        apply Finset.sum_le_sum
        intro i _
        apply leaf_integral
        intro k
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := X+i*H+1+k))
      _ = ((H : ℝ) * (B : ℝ)) * (H : ℝ)^4 / 20 := by simp [nsmul_eq_mul] <;> ring
      _ = _ := by rw [hprod]
  · linarith only [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) X)]

end BinaryLeaf
```
