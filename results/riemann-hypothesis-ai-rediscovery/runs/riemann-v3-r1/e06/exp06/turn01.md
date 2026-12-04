```lean
theorem hardy_pair_schur {a b : ℂ} (hab : a ≠ b)
    (ht : 1 - a*b ≠ 0) (ha : 1 - a^2 ≠ 0) (hb : 1 - b^2 ≠ 0) :
    ∃ x y : ℂ,
      x / (1 - a*b) + y / (1 - b^2) = 1 ∧
      x / (1 - a^2) + y / (1 - a*b) = 1 ∧
      1 - (x + y) = (a*b)^2 := by
  refine ⟨(1 - a*b) * b * (a^2 - 1) / (a-b),
    (1 - a*b) * a * (1 - b^2) / (a-b), ?_, ?_, ?_⟩ <;>
    field_simp [sub_ne_zero.mpr hab, ht, ha, hb] <;> ring

theorem hardy_fit_dual (c v : ℕ → ℂ) {E K : ℝ} {S : ℂ}
    (hE : ∀ N, (∑ k ∈ Finset.range N, ‖c k‖ ^ 2) ≤ E)
    (hK : HasSum (fun k => ‖v k‖ ^ 2) K)
    (hS : HasSum (fun k => c k * v k) S) :
    ‖S‖ ^ 2 ≤ E * K := by
  have hN (N : ℕ) :
      ‖∑ k ∈ Finset.range N, c k * v k‖ ^ 2 ≤
        E * ∑ k ∈ Finset.range N, ‖v k‖ ^ 2 := by
    have h := norm_sum_le (Finset.range N) (fun k => c k * v k)
    simp only [norm_mul] at h
    calc
      _ ≤ (∑ k ∈ Finset.range N, ‖c k‖ * ‖v k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      _ ≤ _ := (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun k => ‖c k‖) (fun k => ‖v k‖)).trans
        (mul_le_mul_of_nonneg_right (hE N)
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  exact le_of_tendsto_of_tendsto' (hS.tendsto_sum_nat.norm.pow 2)
    (tendsto_const_nhds.mul hK.tendsto_sum_nat) hN

theorem hardy_pair_cutoff_arithmetic :
    (1 + 3142211 / 100000000 : ℝ) * (124 / 125)^4 < 1 := by
  norm_num
```
