```lean
namespace GramPhase

theorem twice_cos_increment {k : ℕ} {a b : ℝ}
    (h : b - a = Real.pi * ((k : ℝ) - 1)) :
    2 * Real.cos (2 * (b - a) / 3) = if k % 3 = 1 then 2 else -1 := by
  have hk : (k : ℝ) = ((k % 3 : ℕ) : ℝ) + 3 * ((k / 3 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div k 3).symm
  have harg : 2 * (b - a) / 3 =
      2 * (Real.pi * (((k % 3 : ℕ) : ℝ) - 1)) / 3 +
        ((k / 3 : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [h]
    linear_combination (2 * Real.pi / 3) * hk
  have hper (x : ℝ) :
      Real.cos (x + ((k / 3 : ℕ) : ℝ) * (2 * Real.pi)) = Real.cos x := by
    first
    | exact Real.cos_add_nat_mul_two_pi x (k / 3)
    | simpa [nsmul_eq_mul] using Real.cos_periodic.nat_mul (k / 3) x
  have hc : Real.cos (2 * Real.pi / 3) = -(1/2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = 2 * (Real.pi / 3) by ring,
      Real.cos_two_mul, Real.cos_pi_div_three]
    norm_num
  rw [harg, hper]
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hr with hr | hr | hr <;> rw [hr]
  · change 2 * Real.cos (2 * (Real.pi * ((0 : ℝ) - 1)) / 3) = -1
    rw [show 2 * (Real.pi * ((0 : ℝ) - 1)) / 3 = -(2 * Real.pi / 3) by ring,
      Real.cos_neg, hc]
    norm_num
  · norm_num
  · change 2 * Real.cos (2 * (Real.pi * ((2 : ℝ) - 1)) / 3) = -1
    rw [show 2 * (Real.pi * ((2 : ℝ) - 1)) / 3 = 2 * Real.pi / 3 by ring, hc]
    norm_num

theorem mesh_phase_identity {M : ℕ} (K : Fin M → ℕ) (a b : Fin M → ℝ)
    (h : ∀ j, b j - a j = Real.pi * ((K j : ℝ) - 1)) :
    (M : ℝ) + 2 * (∑ j, Real.cos (2 * (b j - a j) / 3)) =
      3 * ((Finset.univ.filter (fun j => K j % 3 = 1)).card : ℝ) := by
  classical
  calc
    _ = ∑ j, (1 + 2 * Real.cos (2 * (b j - a j) / 3)) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum, nsmul_eq_mul]
    _ = ∑ j, (if K j % 3 = 1 then (3 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [twice_cos_increment (h j)]
      split_ifs <;> norm_num
    _ = _ := by rw [← Finset.sum_filter]; simp [nsmul_eq_mul, mul_comm]

theorem density_of_phase_mean (M : ℝ → ℕ) (C : ℝ → ℝ) (c : ℝ)
    (hmesh : ∀ᶠ T in Filter.atTop,
      4 * (M T : ℝ) + 8 * C T ≤ 3 * (zeroCount T : ℝ) + 9 * (simpleCriticalZeroCount T : ℝ))
    (hM : ∀ η > 0, ∀ᶠ T in Filter.atTop, (1 - η) * (zeroCount T : ℝ) ≤ M T)
    (hC : ∀ η > 0, ∀ᶠ T in Filter.atTop, (c - η) * (zeroCount T : ℝ) ≤ C T) :
    SimpleCriticalLowerDensityAtLeast ((1 + 8*c)/9) := by
  intro ε hε
  filter_upwards [hmesh, hM (3*ε/4) (by positivity), hC (3*ε/4) (by positivity)]
    with T hm hn hc
  linarith only [hm, hn, hc]

end GramPhase
```
