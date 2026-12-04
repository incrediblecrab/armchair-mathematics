```lean
def ternaryJordanWeight (d : ℕ) (w : ℕ → ℂ) (i : ℕ) : ℂ :=
  if i % d + 1 < d then w (i % d)
  else if i < d then 1 else if i < 2 * d then -1 else 0

theorem ternaryJordan_refinement (d : ℕ) (hd : 0 < d) (w : ℕ → ℂ)
    (hw : ∀ i, i + 1 < d → ‖w i‖ = 1) :
    (∀ i, i + 1 < 3 * d → ‖ternaryJordanWeight d w i‖ = 1) ∧
    ternaryJordanWeight d w (3 * d - 1) = 0 ∧
    ∀ (v : ℕ → ℂ) (j : ℕ), j < d →
      (ternaryJordanWeight d w j * v ((j + 1) % d) +
       ternaryJordanWeight d w (d + j) * v ((d + j + 1) % d) +
       ternaryJordanWeight d w (2 * d + j) * v ((2 * d + j + 1) % d)) / 3 =
      if j + 1 < d then w j * v (j + 1) else 0 := by
  have mod₁ (k : ℕ) : (d + k) % d = k % d := by simp [Nat.add_mod]
  have mod₂ (k : ℕ) : (2 * d + k) % d = k % d := by
    rw [two_mul, Nat.add_assoc, mod₁, mod₁]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i % d + 1 < d
    · simpa [ternaryJordanWeight, h] using hw (i % d) h
    · by_cases h₁ : i < d
      · simp [ternaryJordanWeight, h, h₁]
      by_cases h₂ : i < 2 * d
      · simp [ternaryJordanWeight, h, h₁, h₂]
      have he : i = 2 * d + (i - 2 * d) := by omega
      have hm : i % d = i - 2 * d := calc
        i % d = (2 * d + (i - 2 * d)) % d := congrArg (fun k => k % d) he
        _ = (i - 2 * d) % d := mod₂ _
        _ = i - 2 * d := Nat.mod_eq_of_lt (by omega)
      omega
  · have he : 3 * d - 1 = 2 * d + (d - 1) := by omega
    rw [he, ternaryJordanWeight, mod₂, Nat.mod_eq_of_lt (show d - 1 < d by omega)]
    simp [show ¬ d - 1 + 1 < d by omega,
      show ¬ 2 * d + (d - 1) < d by omega,
      show ¬ 2 * d + (d - 1) < 2 * d by omega]
  · intro v j hj
    simp only [ternaryJordanWeight, Nat.add_assoc, mod₁, mod₂, Nat.mod_eq_of_lt hj]
    by_cases h : j + 1 < d
    · simp [h, Nat.mod_eq_of_lt h] <;> ring
    · simp [h, hj, show ¬ d + j < d by omega, show d + j < 2 * d by omega,
        show ¬ 2 * d + j < d by omega, show ¬ 2 * d + j < 2 * d by omega]
```
