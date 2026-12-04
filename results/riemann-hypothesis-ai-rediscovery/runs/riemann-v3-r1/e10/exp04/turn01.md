```lean
theorem dyadicNewton_second_even_moment {ι : Type*} (a : ι → ℂ) (t : ι → ℝ)
    {c₀ c₁ : ℂ} (h₀ : HasSum (fun n => a n * (t n : ℂ)) c₀)
    (h₁ : HasSum (fun n => a n * (t n : ℂ) * (1 - (t n : ℂ))) c₁) :
    HasSum (fun n => a n * (t n : ℂ)^2) (c₀ - c₁) := by
  convert h₀.sub h₁ using 1
  funext n
  change a n * (t n : ℂ)^2 = a n * (t n : ℂ) - a n * (t n : ℂ) * (1 - (t n : ℂ))
  ring

theorem dyadicNewton_two_node_energy (c₀ c₁ : ℂ) :
    ‖c₀ / 2‖^2 / (2 / 5) +
      ‖(c₀ - c₁) / 4 - (2 / 9 : ℂ) / (2 / 5) * (c₀ / 2)‖^2 /
        (2 / 13 - (2 / 9)^2 / (2 / 5)) =
      5 * ‖c₀‖^2 / 8 + 13 * ‖c₀ + 9 * c₁‖^2 / 512 := by
  rw [show (c₀ - c₁) / 4 - (2 / 9 : ℂ) / (2 / 5) * (c₀ / 2) =
    -(c₀ + 9 * c₁) / 36 by ring]
  simp only [norm_div, norm_neg]
  norm_num <;> ring
```
