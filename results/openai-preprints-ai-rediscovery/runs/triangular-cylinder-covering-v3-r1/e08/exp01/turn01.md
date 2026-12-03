```lean
theorem cornerSwitch_charge
    (ab ab' ac ac' ad ad' bc bd cd : ℝ) :
    let E₁ := ab + ac + bc - 1
    let E₂ := ab + ad + bd - 1
    let E₃ := ac + ad + cd - 1
    let E₁' := ab' + ac' + bc - 1
    let E₂' := ab' + ad' + bd - 1
    let E₃' := ac' + ad' + cd - 1
    2 * (ab - ab') ≤ max E₁ 0 + max (-E₁') 0 +
      max E₂ 0 + max (-E₂') 0 + max (-E₃) 0 + max E₃' 0 := by
  intro E₁ E₂ E₃ E₁' E₂' E₃'
  have he : 2 * (ab - ab') = E₁ + (-E₁') + E₂ + (-E₂') + (-E₃) + E₃' := by
    dsimp [E₁,E₂,E₃,E₁',E₂',E₃']
    ring
  rw [he]
  gcongr <;> exact le_max_left _ _
```
