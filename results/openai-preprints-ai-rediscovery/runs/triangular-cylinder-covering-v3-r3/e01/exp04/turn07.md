```lean
-- Three successive positive gaps between the four vertex heights.
-- On the middle interval the normalized section area is the expression on the left.
theorem middle_section_square (x y z t : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) :
    t^2 / (x * (x+y) * (x+y+z)) - (t-x)^2 / (x * y * (y+z)) =
      1 / (x+2*y+z) -
        ((x+2*y+z)*t - (x+y)*(x+y+z))^2 /
          ((x+2*y+z)*(x+y)*(x+y+z)*y*(y+z)) := by
  have ha : 0 < x+y := by positivity
  have hb : 0 < x+y+z := by positivity
  have hc : 0 < y+z := by positivity
  have hd : 0 < x+2*y+z := by positivity
  field_simp
  <;> ring

theorem middle_section_maximum (x y z : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) :
    IsGreatest ((fun t : ℝ =>
      t^2 / (x*(x+y)*(x+y+z)) - (t-x)^2 / (x*y*(y+z))) '' Icc x (x+y))
      (1 / (x+2*y+z)) := by
  have hm : 0 < x+2*y+z := by positivity
  let t := (x+y)*(x+y+z)/(x+2*y+z)
  constructor
  · refine ⟨t, ⟨(le_div_iff₀ hm).2 ?_, (div_le_iff₀ hm).2 ?_⟩, ?_⟩
    · nlinarith [mul_pos hy hz, sq_nonneg y]
    · nlinarith [mul_pos hx hy, sq_nonneg y]
    · change _ - _ = _
      rw [middle_section_square x y z t hx hy hz]
      have ht : (x+2*y+z)*t = (x+y)*(x+y+z) := by
        dsimp [t]
        field_simp
      simp [ht]
  · rintro _ ⟨s, _, rfl⟩
    rw [middle_section_square x y z s hx hy hz]
    exact sub_le_self _ (by positivity)

-- A rational independent triple for the regular tetrahedron. In cube-normalized
-- normal coordinates the best single section gives exactly the value below.
def tripleScore (x y z : ℝ) : ℝ :=
  min |x| (min |(4*x + 8*y + z)/9| |(4*x - 8*y + z)/9|)

theorem tripleScore_maximum :
    IsGreatest {r : ℝ | ∃ x y z : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ |z| ≤ 1 ∧
        r = tripleScore x y z} (9/13) := by
  constructor
  · refine ⟨9/13, 1, -1, ?_⟩
    norm_num [tripleScore, min_def]
  · rintro _ ⟨x, y, z, hx, hy, hz, rfl⟩
    rw [abs_le] at hx hy hz
    by_contra! h
    simp only [tripleScore, lt_min_iff, lt_abs] at h
    rcases h with ⟨h₁, h₂, h₃⟩
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      rcases h₃ with h₃ | h₃ <;> linarith

example : (18/13 : ℝ) < Real.sqrt 2 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith [Real.sqrt_nonneg 2]
```
