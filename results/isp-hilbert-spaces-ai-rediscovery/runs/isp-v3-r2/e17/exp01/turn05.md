```lean
open scoped BigOperators

def ternaryCarryWeight (a : ℕ → ℝ) (k n : ℕ) : ℝ :=
  if n % 3 = 0 then a k else if n % 3 = 1 then -(a k)
  else ternaryCarryWeight a (k + 1) (n / 3)
termination_by n
decreasing_by omega

def carryWindow (w : ℕ → ℝ) (s len : ℕ) : ℝ :=
  ∏ i ∈ Finset.range len, w (s + i)

theorem carryWindow_add (w : ℕ → ℝ) (s t u : ℕ) :
    carryWindow w s (t + u) = carryWindow w s t * carryWindow w (s + t) u := by
  simp only [carryWindow, Finset.prod_range_add, Nat.add_assoc]

theorem carryWindow_three (a : ℕ → ℝ) (k s : ℕ) :
    carryWindow (ternaryCarryWeight a k) s 3 =
      -(a k)^2 * ternaryCarryWeight a (k + 1) (s / 3) := by
  have h₀ (n : ℕ) (hn : n % 3 = 0) : ternaryCarryWeight a k n = a k := by
    rw [ternaryCarryWeight, if_pos hn]
  have h₁ (n : ℕ) (hn : n % 3 = 1) : ternaryCarryWeight a k n = -(a k) := by
    rw [ternaryCarryWeight, if_neg (by omega), if_pos hn]
  have h₂ (n : ℕ) (hn : n % 3 = 2) :
      ternaryCarryWeight a k n = ternaryCarryWeight a (k + 1) (n / 3) := by
    rw [ternaryCarryWeight, if_neg (by omega), if_neg (by omega)]
  have hprod (w : ℕ → ℝ) :
      carryWindow w s 3 = w s * w (s + 1) * w (s + 2) := by
    simp [carryWindow, Finset.prod_range_succ]
  rw [hprod]
  have hs : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases hs with h | h | h
  · rw [h₀ s h, h₁ (s + 1) (by omega), h₂ (s + 2) (by omega),
      show (s + 2) / 3 = s / 3 by omega]
    ring
  · rw [h₁ s h, h₂ (s + 1) (by omega), h₀ (s + 2) (by omega),
      show (s + 1) / 3 = s / 3 by omega]
    ring
  · rw [h₂ s h, h₀ (s + 1) (by omega), h₁ (s + 2) (by omega)]
    ring

theorem carryWindow_triples (a : ℕ → ℝ) (k s N : ℕ) :
    carryWindow (ternaryCarryWeight a k) s (3 * N) =
      (-(a k)^2)^N * carryWindow (ternaryCarryWeight a (k + 1)) (s / 3) N := by
  induction N with
  | zero => simp [carryWindow]
  | succ N ih =>
    rw [Nat.mul_succ, carryWindow_add, ih, carryWindow_three,
      show (s + 3 * N) / 3 = s / 3 + N by omega,
      show carryWindow (ternaryCarryWeight a (k + 1)) (s / 3) (N + 1) =
        carryWindow (ternaryCarryWeight a (k + 1)) (s / 3) N *
          ternaryCarryWeight a (k + 1) (s / 3 + N) by
        simp only [carryWindow, Finset.prod_range_succ], pow_succ]
    ring

def ternaryCutScale (a : ℕ → ℝ) (k h : ℕ) : ℝ :=
  match h with
  | 0 => 1
  | j + 1 => (-(a k)^2)^(3^j) * ternaryCutScale a (k + 1) j

theorem carryWindow_cut (a : ℕ → ℝ) (k s h : ℕ) :
    carryWindow (ternaryCarryWeight a k) s (3^h) =
      ternaryCutScale a k h * ternaryCarryWeight a (k + h) (s / 3^h) := by
  induction h generalizing k s with
  | zero => simp [carryWindow, ternaryCutScale]
  | succ h ih =>
    rw [pow_succ' (3 : ℕ), carryWindow_triples, ih]
    simp only [ternaryCutScale, Nat.div_div_eq_div_mul, Nat.add_assoc, Nat.add_comm 1 h,
      Nat.succ_eq_add_one, mul_assoc]
```
