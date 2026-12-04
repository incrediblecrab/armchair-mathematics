```lean
theorem reciprocal_even_pick_two_minors :
    let a : ℝ := 12 / Real.pi ^ 2
    let b : ℝ := 120 / Real.pi ^ 4
    let A := ((5/4 : ℝ)^2 - a^2) / (1 - (1/2 : ℝ)^2)
    let B := ((5/4 : ℝ)^2 - a*b) / (1 - (1/2 : ℝ)*(3/4))
    let C := ((5/4 : ℝ)^2 - b^2) / (1 - (3/4 : ℝ)^2)
    0.111 ≤ A ∧ 0.0001 ≤ A*C - B^2 := by
  intro a b A B C
  have hp (n : ℕ) :
      (3.1415 : ℝ)^n ≤ Real.pi^n ∧ Real.pi^n ≤ (3.1416 : ℝ)^n :=
    ⟨pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le n,
     pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le n⟩
  have ha : 1.2158 ≤ a ∧ a ≤ 1.216 := by
    dsimp only [a]
    rw [le_div_iff₀ (pow_pos Real.pi_pos 2), div_le_iff₀ (pow_pos Real.pi_pos 2)]
    constructor <;> nlinarith only [(hp 2).1, (hp 2).2]
  have hb : 1.2318 ≤ b ∧ b ≤ 1.2321 := by
    dsimp only [b]
    rw [le_div_iff₀ (pow_pos Real.pi_pos 4), div_le_iff₀ (pow_pos Real.pi_pos 4)]
    constructor <;> nlinarith only [(hp 4).1, (hp 4).2]
  have ha0 : 0 ≤ a := by linarith only [ha.1]
  have hb0 : 0 ≤ b := by linarith only [hb.1]
  have hA : 0.111 ≤ A := by
    dsimp only [A]
    nlinarith only [pow_le_pow_left₀ ha0 ha.2 2]
  have hC : 0.101 ≤ C := by
    dsimp only [C]
    nlinarith only [pow_le_pow_left₀ hb0 hb.2 2]
  have hB : 0 ≤ B ∧ B ≤ 0.105 := by
    dsimp only [B]
    constructor
    · nlinarith only [mul_le_mul ha.2 hb.2 hb0 (by norm_num : (0 : ℝ) ≤ 1.216)]
    · nlinarith only [mul_le_mul ha.1 hb.1 (by norm_num : (0 : ℝ) ≤ 1.2318) ha0]
  refine ⟨hA, ?_⟩
  have hAC := mul_le_mul hA hC (by norm_num : (0 : ℝ) ≤ 0.101)
    (show 0 ≤ A by linarith only [hA])
  nlinarith only [hAC, pow_le_pow_left₀ hB.1 hB.2 2]
```
