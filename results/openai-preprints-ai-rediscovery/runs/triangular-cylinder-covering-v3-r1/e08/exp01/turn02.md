```lean
theorem corner_opposite_charge (ab ac ad bc bd cd : ℝ) :
    let E₁ := ab + ac + bc - 1
    let E₂ := ab + ad + bd - 1
    let E₃ := ac + ad + cd - 1
    let E₄ := bc + bd + cd - 1
    2 * |ab - cd| ≤ |E₁| + |E₂| + |E₃| + |E₄| := by
  intro E₁ E₂ E₃ E₄
  have he : 2 * (ab - cd) = E₁ + E₂ + (-E₃) + (-E₄) := by
    dsimp [E₁, E₂, E₃, E₄]
    ring
  calc
    2 * |ab - cd| = |2 * (ab - cd)| := by rw [abs_mul]; norm_num
    _ = _ := congrArg abs he
    _ ≤ |E₁ + E₂ + (-E₃)| + |-E₄| := abs_add_le _ _
    _ ≤ (|E₁ + E₂| + |-E₃|) + |-E₄| := by gcongr; exact abs_add_le _ _
    _ ≤ ((|E₁| + |E₂|) + |-E₃|) + |-E₄| := by gcongr; exact abs_add_le _ _
    _ = _ := by simp

theorem corner_good_tuple_matching (ab ac ad bc bd cd : ℝ)
    (hab : ab = 0 ∨ ab = 1) (hac : ac = 0 ∨ ac = 1) (had : ad = 0 ∨ ad = 1)
    (h₁ : ab + ac + bc = 1) (h₂ : ab + ad + bd = 1)
    (h₃ : ac + ad + cd = 1) (h₄ : bc + bd + cd = 1) :
    ab = cd ∧ ac = bd ∧ ad = bc ∧
      ((ab = 1 ∧ ac = 0 ∧ ad = 0) ∨ (ab = 0 ∧ ac = 1 ∧ ad = 0) ∨
       (ab = 0 ∧ ac = 0 ∧ ad = 1)) := by
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have hs : ab + ac + ad = 1 := by linarith
  rcases hab with h | h <;> rcases hac with i | i <;> rcases had with j | j <;>
    simp_all
```
