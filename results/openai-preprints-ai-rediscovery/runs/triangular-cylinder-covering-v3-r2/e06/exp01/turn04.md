```lean
namespace FourGeneratorBall

theorem ball_lifts_pointwise (x y z : ℝ) (hr : x^2+y^2+z^2 ≤ 8) :
    ∃ a b c d : ℝ, a ∈ Icc (-1 : ℝ) 1 ∧ b ∈ Icc (-1 : ℝ) 1 ∧
      c ∈ Icc (-1 : ℝ) 1 ∧ d ∈ Icc (-1 : ℝ) 1 ∧
      a+b-c-d = x ∧ a-b+c-d = y ∧ a-b-c+d = z := by
  have pair (u v : ℝ) (h : u^2+v^2 ≤ 8) : |u|+|v| ≤ 4 := by
    have hh : (|u|+|v|)^2 ≤ (4:ℝ)^2 := by
      nlinarith only [sq_abs u, sq_abs v, sq_nonneg (|u|-|v|), h]
    simpa [abs_of_nonneg (add_nonneg (abs_nonneg u) (abs_nonneg v))] using sq_le_sq.mp hh
  have hxy := pair x y (by linarith [sq_nonneg z])
  have hxz := pair x z (by linarith [sq_nonneg y])
  have hyz := pair y z (by linarith [sq_nonneg x])
  let A := x+y+z
  let B := x-y-z
  let C := -x+y-z
  let D := -x-y+z
  let M := max (max A B) (max C D)
  have hc (s : ℝ) (hs : s = A ∨ s = B ∨ s = C ∨ s = D) :
      1+(s-M)/4 ∈ Icc (-1 : ℝ) 1 := by
    have hlu : s ≤ M := by
      rcases hs with rfl | rfl | rfl | rfl <;> dsimp only [M] <;> apply_rules [le_max_of_le_left,
        le_max_of_le_right, le_max_left, le_max_right, le_rfl]
    have hll : M ≤ s+8 := by
      dsimp only [M]
      refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
      all_goals
        rcases hs with rfl | rfl | rfl | rfl <;> dsimp only [A,B,C,D] <;>
          linarith only [hxy,hxz,hyz,le_abs_self x,le_abs_self y,le_abs_self z,
            neg_le_abs x,neg_le_abs y,neg_le_abs z]
    constructor <;> linarith
  refine ⟨_, _, _, _, hc A (Or.inl rfl), hc B (Or.inr (Or.inl rfl)),
    hc C (Or.inr (Or.inr (Or.inl rfl))), hc D (Or.inr (Or.inr (Or.inr rfl))),
    ?_, ?_, ?_⟩ <;> dsimp only [A,B,C,D] <;> ring

theorem sorted_shadow_comparison (x y z : ℝ) (hxy : y ≤ x) (hyz : z ≤ y) (hz : 0 ≤ z) :
    let brightness := 8*(|x+y|+|x-y|+|x+z|+|x-z|+|y+z|+|y-z|)
    Real.pi/(2*Real.sqrt 5)*brightness ≤ 8*Real.pi*Real.sqrt (x^2+y^2+z^2) := by
  dsimp only
  rw [abs_of_nonneg (by linarith : 0 ≤ x+y), abs_of_nonneg (by linarith : 0 ≤ x-y),
    abs_of_nonneg (by linarith : 0 ≤ x+z), abs_of_nonneg (by linarith : 0 ≤ x-z),
    abs_of_nonneg (by linarith : 0 ≤ y+z), abs_of_nonneg (by linarith : 0 ≤ y-z)]
  have hs : (2*x+y)^2 ≤ 5*(x^2+y^2+z^2) := by
    nlinarith only [sq_nonneg (x-2*y), sq_nonneg z]
  have h := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (by linarith), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5)] at h
  have hd : 0 < Real.sqrt 5 := by positivity
  calc
    _ = (8*Real.pi) * ((2*x+y)/Real.sqrt 5) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mpr (by linarith only [h]))
      (by positivity)

end FourGeneratorBall
```
