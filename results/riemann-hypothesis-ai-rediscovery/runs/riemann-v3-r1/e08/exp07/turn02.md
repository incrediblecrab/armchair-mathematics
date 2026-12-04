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
    apply (le_div_iff₀ (by norm_num)).2
    nlinarith only [pow_le_pow_left₀ ha0 ha.2 2]
  have hC : 0.101 ≤ C := by
    dsimp only [C]
    apply (le_div_iff₀ (by norm_num)).2
    nlinarith only [pow_le_pow_left₀ hb0 hb.2 2]
  have hB : 0 ≤ B ∧ B ≤ 0.105 := by
    dsimp only [B]
    constructor
    · apply (le_div_iff₀ (by norm_num)).2
      nlinarith only [mul_le_mul ha.2 hb.2 hb0 (by norm_num : (0 : ℝ) ≤ 1.216)]
    · apply (div_le_iff₀ (by norm_num)).2
      nlinarith only [mul_le_mul ha.1 hb.1 (by norm_num : (0 : ℝ) ≤ 1.2318) ha0]
  have hAC := mul_le_mul hA hC (by norm_num : (0 : ℝ) ≤ 0.101)
    (show 0 ≤ A by linarith only [hA])
  exact ⟨hA, by nlinarith only [hAC, pow_le_pow_left₀ hB.1 hB.2 2]⟩

theorem reciprocal_even_factor_sq {x y j : ℝ}
    (hl : 1/2 < x) (hu : x ≤ 1) (hj : 1 ≤ j) :
    ((2*j-x)^2 + y^2) / ((2*j+x-1)^2 + y^2) ≤
      1 - 2*(x-1/2)/(j+1+y^2) := by
  let D := (2*j+x-1)^2 + y^2
  have ht : 0 < 2*j+x-1 := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 0 < j+1+y^2 := by linarith [sq_nonneg y]
  have hbound : D ≤ (4*j-1)*(j+1+y^2) := by
    have hs := pow_le_pow_left₀ ht.le (show 2*j+x-1 ≤ 2*j by linarith) 2
    dsimp only [D]
    nlinarith only [hj, hs, mul_nonneg (show 0 ≤ 4*j-2 by linarith) (sq_nonneg y)]
  calc
    _ = 1 - (4*j-1)*(2*x-1)/D := by
      change ((2*j-x)^2 + y^2) / D = _
      field_simp [hD.ne']
      dsimp only [D]
      ring
    _ ≤ _ := by
      apply sub_le_sub_left
      apply (div_le_div_iff₀ hK hD).2
      nlinarith only [mul_le_mul_of_nonneg_left hbound (show 0 ≤ 2*x-1 by linarith)]
```
