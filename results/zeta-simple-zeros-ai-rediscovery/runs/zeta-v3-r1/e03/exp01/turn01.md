```lean
theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

-- At a line zero of order m, the common factor of ξ and ξ + uξ′
-- has order m - 1. The excess in twice that order is exactly m - 2
-- (truncated subtraction), after simple zeros are excluded.
theorem line_multiplicity_balance (L : Finset ℂ) (m : ℂ → ℕ) :
    (∑ z ∈ L, m z) + (∑ z ∈ L, (m z - 2)) =
      (∑ z ∈ L, if m z = 1 then 1 else 0) + 2 * (∑ z ∈ L, (m z - 1)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by
    split_ifs <;> omega
```
