```lean
noncomputable def quarterGridObjectives : Set ℝ :=
  {x | ∃ a b c d e f : ℝ,
    x = 4*a + 12*b + 4*c + 16*d + 24*e + 4*f ∧
    (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f) ∧
    (2*a + 2*b ≤ 4 ∧ 2*d + e ≤ 4 ∧ 2*f ≤ 4 ∧ 2*b + c ≤ 4 ∧
     2*e ≤ 4 ∧ f ≤ 4 ∧ 2*b ≤ 4 ∧ d ≤ 4 ∧ a ≤ 4 ∧ 2*c ≤ 4 ∧
     e ≤ 4 ∧ b ≤ 4) ∧
    (4*e ≤ 4*Real.sqrt 2 ∧ b+c+f ≤ 4*Real.sqrt 2 ∧
     2*d ≤ 4*Real.sqrt 2 ∧ a ≤ 4*Real.sqrt 2 ∧
     2*e ≤ 4*Real.sqrt 2 ∧ b ≤ 4*Real.sqrt 2)}

theorem quarterGrid_exact :
    IsGreatest quarterGridObjectives (64 + 16*Real.sqrt 2) ∧
    64 + 16*Real.sqrt 2 < 96 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hi : Real.sqrt 2 < 2 := by
    nlinarith only [hs, sq_nonneg (Real.sqrt 2 - 1)]
  have lo : 5 ≤ 4*Real.sqrt 2 := by
    by_contra! h
    nlinarith only [h, hs,
      mul_nonneg (sub_nonneg.mpr h.le) (Real.sqrt_nonneg 2)]
  refine ⟨⟨?_, ?_⟩, by linarith only [hi]⟩
  · refine ⟨1, 1, 2, 2 - Real.sqrt 2 / 2, Real.sqrt 2, 2, ?_⟩
    repeat' apply And.intro
    all_goals linarith only [hi, lo]
  · rintro x ⟨a, b, c, d, e, f, hx, _, ⟨h₁, h₂, h₃, h₄, _⟩, ⟨h₅, _⟩⟩
    linarith only [hx, h₁, h₂, h₃, h₄, h₅]
```
