```lean
open Filter
open scoped Topology BigOperators

theorem shiftGram_fixed_direction
    (E : ℕ → EuclideanSpace ℂ (Fin 2) → ℝ)
    (hc : ∀ N, Continuous (E N))
    (hm : ∀ v, Monotone (fun N => E N v))
    (B : ℝ)
    (hb : ∀ N, ∃ v, ‖v‖ = 1 ∧ E N v ≤ B) :
    ∃ v, ‖v‖ = 1 ∧ ∀ N, E N v ≤ B := by
  choose x hx hBx using hb
  have hxS (n : ℕ) : x n ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    simpa [Metric.mem_sphere] using hx n
  obtain ⟨v, hv, φ, hφ, hlim⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin 2)) 1).tendsto_subseq hxS
  refine ⟨v, by simpa [Metric.mem_sphere] using hv, fun N => ?_⟩
  have hclosed : IsClosed {w | E N w ≤ B} := isClosed_le (hc N) continuous_const
  apply hclosed.mem_of_tendsto hlim
  filter_upwards [eventually_ge_atTop N] with k hk
  exact (hm (x (φ k)) (hk.trans (hφ.id_le k))).trans (hBx (φ k))

noncomputable def shiftGramWeight (α : ℝ) (N i : ℕ) : ℝ :=
  ∏ k ∈ Finset.range N, (((i : ℝ) - k) / ((i : ℝ) + k + 2 - α))

noncomputable def shiftGramResidual (α : ℝ) (N i j : ℕ) : ℝ :=
  shiftGramWeight α N i * shiftGramWeight α N j /
    (2 * ((i : ℝ) + j + 2 - α))

theorem shiftGram_pivot_pos {α : ℝ} (hα : α < 2) (N : ℕ) :
    0 < shiftGramResidual α N N N := by
  have hw : 0 < shiftGramWeight α N N := by
    apply Finset.prod_pos
    intro k hk
    have hkn : (k : ℝ) < N := by exact_mod_cast Finset.mem_range.mp hk
    exact div_pos (sub_pos.mpr hkn)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact div_pos (mul_pos hw hw) (by linarith [Nat.cast_nonneg (α := ℝ) N])

theorem shiftGram_schur_step {α : ℝ} (hα : α < 2) (N i j : ℕ) :
    shiftGramResidual α (N + 1) i j =
      shiftGramResidual α N i j -
        shiftGramResidual α N i N * shiftGramResidual α N N j /
          shiftGramResidual α N N N := by
  have hp := (shiftGram_pivot_pos hα N).ne'
  have hw : shiftGramWeight α N N ≠ 0 := by
    intro h
    exact hp (by simp [shiftGramResidual, h])
  have hd (a b : ℕ) : (a : ℝ) + b + 2 - α ≠ 0 := by
    linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have hnext (a : ℕ) : shiftGramWeight α (N + 1) a =
      shiftGramWeight α N a * (((a : ℝ) - N) / ((a : ℝ) + N + 2 - α)) := by
    simp only [shiftGramWeight, Finset.prod_range_succ]
  simp only [shiftGramResidual, hnext]
  field_simp [hd, hw] <;> ring
```
