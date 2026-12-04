```lean
namespace ShellJets

private theorem real_cube (a : ℝ) : ∃ b : ℝ, b ^ 3 = a := by
  have pos (v : ℝ) (hv : 0 < v) : Real.exp (Real.log v / 3) ^ 3 = v := by
    rw [← Real.exp_nat_mul]
    convert Real.exp_log hv using 1 <;> congr 1 <;> push_cast <;> ring
  rcases lt_trichotomy a 0 with h | h | h
  · refine ⟨-Real.exp (Real.log (-a) / 3), ?_⟩
    linear_combination -(pos (-a) (neg_pos.mpr h))
  · exact ⟨0, by simp [h]⟩
  · exact ⟨_, pos a h⟩

private theorem dilation_moments (A B C : ℝ) :
    ∃ x y z : ℝ,
      x^3 / 3^3 + y^3 / 9^3 + z^3 / 27^3 = A ∧
      x^3 / 3^5 + y^3 / 9^5 + z^3 / 27^5 = B ∧
      x^3 / 3^7 + y^3 / 9^7 + z^3 / 27^7 = C := by
  let w := fun i j k : ℝ => (C - (j+k)*B + j*k*A) / ((i-j)*(i-k))
  obtain ⟨x, hx⟩ := real_cube (3^3 * w (1/9) (1/81) (1/729))
  obtain ⟨y, hy⟩ := real_cube (9^3 * w (1/81) (1/9) (1/729))
  obtain ⟨z, hz⟩ := real_cube (27^3 * w (1/729) (1/9) (1/81))
  refine ⟨x, y, z, ?_, ?_, ?_⟩ <;>
    rw [hx, hy, hz] <;> norm_num [w] <;> ring

theorem simultaneous_calibration
    (c₂ t₂ t₄ t₆ s₂ s₄ s₆ J₂ J₄ : ℝ) (c₄ : ℝ → ℝ → ℝ → ℝ)
    (hs₂ : s₂ ≠ 0) (hs₄ : s₄ ≠ 0) (hs₆ : s₆ ≠ 0)
    (hJ₂ : 0 < J₂) (hJ₄ : 0 < J₄) (hc₄ : ∀ x y z, 0 < c₄ x y z) :
    ∃ x y z d e : ℝ,
      c₂ - 16/105 * J₂ * e * (3*d + e) = 0 ∧
      c₄ x y z - 16/231 * J₄ * e^2 = 0 ∧
      t₂ + s₂ * (x^3 / 3^3 + y^3 / 9^3 + z^3 / 27^3) = 0 ∧
      t₄ + s₄ * (x^3 / 3^5 + y^3 / 9^5 + z^3 / 27^5) = 0 ∧
      t₆ + s₆ * (x^3 / 3^7 + y^3 / 9^7 + z^3 / 27^7) = 0 := by
  obtain ⟨x, y, z, hx, hy, hz⟩ :=
    dilation_moments (-t₂/s₂) (-t₄/s₄) (-t₆/s₆)
  let e := Real.sqrt (231 * c₄ x y z / (16*J₄))
  have hp : 0 < 231 * c₄ x y z / (16*J₄) :=
    div_pos (mul_pos (by norm_num) (hc₄ x y z)) (mul_pos (by norm_num) hJ₄)
  have he : 0 < e := Real.sqrt_pos.mpr hp
  have he₂ : e^2 = 231 * c₄ x y z / (16*J₄) := Real.sq_sqrt hp.le
  refine ⟨x, y, z, (105*c₂/(16*J₂*e) - e)/3, e, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hJ₂.ne', he.ne'] <;> ring
  · rw [he₂]
    field_simp [hJ₄.ne'] <;> ring
  · rw [hx]
    field_simp [hs₂] <;> ring
  · rw [hy]
    field_simp [hs₄] <;> ring
  · rw [hz]
    field_simp [hs₆] <;> ring

end ShellJets
```
