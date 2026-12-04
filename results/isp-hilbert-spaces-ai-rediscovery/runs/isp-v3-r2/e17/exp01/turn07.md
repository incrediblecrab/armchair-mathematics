```lean
open Filter Topology

def ternaryCarryWeight (a : ℕ → ℝ) (k n : ℕ) : ℝ :=
  if n % 3 = 0 then a k else if n % 3 = 1 then -(a k)
  else ternaryCarryWeight a (k + 1) (n / 3)
termination_by n
decreasing_by omega

theorem ternaryCarryWeight_abs_le (a : ℕ → ℝ) (ha : Antitone a)
    (hpos : ∀ k, 0 ≤ a k) (n k : ℕ) : |ternaryCarryWeight a k n| ≤ a k := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rw [ternaryCarryWeight]
    split_ifs with h₀ h₁
    · simp [abs_of_nonneg (hpos k)]
    · simp [abs_of_nonneg (hpos k)]
    · exact (ih (n / 3) (by omega) (k + 1)).trans (ha (Nat.le_succ k))

noncomputable def ternaryPairMultiplier (a : ℕ → ℝ) (k n : ℕ) : ℝ :=
  -3 * (ternaryCarryWeight a k n * ternaryCarryWeight a k (n + 1)) / (a k)^2

theorem ternaryPairMultiplier_triple (a : ℕ → ℝ) (k j : ℕ) (ha : a k ≠ 0) :
    ternaryPairMultiplier a k (3*j) = 3 ∧
    ternaryPairMultiplier a k (3*j+1) = 3 * ternaryCarryWeight a (k+1) j / a k ∧
    ternaryPairMultiplier a k (3*j+2) = -(3 * ternaryCarryWeight a (k+1) j / a k) := by
  have h₀ (t : ℕ) : ternaryCarryWeight a k (3*t) = a k := by
    rw [ternaryCarryWeight, if_pos (by omega)]
  have h₁ (t : ℕ) : ternaryCarryWeight a k (3*t+1) = -(a k) := by
    rw [ternaryCarryWeight, if_neg (by omega), if_pos (by omega)]
  have h₂ (t : ℕ) :
      ternaryCarryWeight a k (3*t+2) = ternaryCarryWeight a (k+1) t := by
    rw [ternaryCarryWeight, if_neg (by omega), if_neg (by omega),
      show (3*t+2)/3 = t by omega]
  simp only [ternaryPairMultiplier, show 3*j+1+1 = 3*j+2 by omega,
    show 3*j+2+1 = 3*(j+1) by omega, h₀, h₁, h₂]
  exact ⟨by field_simp [ha], by field_simp [ha], by field_simp [ha]⟩

theorem ternary_fresh_digit_exact_moments (a : ℕ → ℝ) (k j : ℕ) (ha : a k ≠ 0) :
    let F := ternaryPairMultiplier a k
    (F (3*j) + F (3*j+1) + F (3*j+2)) / 3 = 1 ∧
    ((F (3*j))^2 + (F (3*j+1))^2 + (F (3*j+2))^2) / 3 =
      3 + 6 * (ternaryCarryWeight a (k+1) j / a k)^2 := by
  dsimp only
  obtain ⟨h₀, h₁, h₂⟩ := ternaryPairMultiplier_triple a k j ha
  rw [h₀, h₁, h₂]
  constructor <;> ring

theorem ternary_fresh_digit_second_moment_bounds (a : ℕ → ℝ) (ha : Antitone a)
    (hpos : ∀ k, 0 < a k) (k j : ℕ) :
    let F := ternaryPairMultiplier a k
    let μ := ((F (3*j))^2 + (F (3*j+1))^2 + (F (3*j+2))^2) / 3
    3 ≤ μ ∧ μ ≤ 3 + 6 * (a (k+1) / a k)^2 := by
  dsimp only
  rw [(ternary_fresh_digit_exact_moments a k j (hpos k).ne').2]
  have hr : |ternaryCarryWeight a (k+1) j / a k| ≤ a (k+1) / a k := by
    rw [abs_div, abs_of_pos (hpos k)]
    exact div_le_div_of_nonneg_right
      (ternaryCarryWeight_abs_le a ha (fun i => (hpos i).le) j (k+1)) (hpos k).le
  have hs := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at hs
  constructor <;> nlinarith [sq_nonneg (ternaryCarryWeight a (k+1) j / a k)]

noncomputable def ternaryAmplitude (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ (3 ^ m : ℕ)

theorem ternaryAmplitude_ratio (m : ℕ) :
    ternaryAmplitude (m + 1) / ternaryAmplitude m = ternaryAmplitude m ^ 2 := by
  have hp : ternaryAmplitude m ≠ 0 := by unfold ternaryAmplitude; positivity
  have he : ternaryAmplitude (m+1) = ternaryAmplitude m ^ 3 := by
    simp only [ternaryAmplitude, pow_succ (3 : ℕ) m, pow_mul]
  rw [he, div_eq_iff hp, pow_succ]

theorem ternaryAmplitude_ratio_tendsto :
    Tendsto (fun m => ternaryAmplitude (m + 1) / ternaryAmplitude m) atTop (𝓝 0) := by
  have hg (n : ℕ) : n < 3 ^ n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hexp : Tendsto (fun m : ℕ => 3 ^ m) atTop atTop :=
    tendsto_atTop_mono (fun m => (hg m).le) tendsto_id
  have h : Tendsto ternaryAmplitude atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp hexp
  simpa only [ternaryAmplitude_ratio, zero_pow (by decide : 2 ≠ 0)] using h.pow 2
```
