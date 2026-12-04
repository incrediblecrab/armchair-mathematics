```lean
open Filter Topology in
theorem fast_weighted_approximants
    {E ι : Type} [MetricSpace E] (u : ι → E) (A : E)
    (hA : A ∈ closure (Set.range u)) :
    ∃ k : ℕ → ι, Tendsto (fun n => u (k n)) atTop (𝓝 A) ∧
      ∀ n : ℕ, dist (u (k (n + 1))) (u (k n)) / (1 / 2 : ℝ) ^ n ≤
        (1 / 2 : ℝ) ^ (n + 2) := by
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hlt : r < 1 := by norm_num [r]
  have hchoose (n : ℕ) : ∃ i, dist (u i) A < (r ^ n * r ^ n) / 16 := by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp hA
      ((r ^ n * r ^ n) / 16) (by positivity)
    exact ⟨i, by simpa [dist_comm] using hi⟩
  choose k hk using hchoose
  refine ⟨k, ?_, ?_⟩
  · have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hlt
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => (hk n).le)
    simpa using (hp.mul hp).div_const 16
  · intro n
    change dist (u (k (n + 1))) (u (k n)) / r ^ n ≤ r ^ (n + 2)
    apply (div_le_iff₀ (pow_pos hr n)).mpr
    calc
      _ ≤ dist (u (k (n + 1))) A + dist (u (k n)) A := dist_triangle_right _ _ _
      _ ≤ r ^ (n + 1) * r ^ (n + 1) / 16 + r ^ n * r ^ n / 16 :=
        add_le_add (hk (n + 1)).le (hk n).le
      _ ≤ r ^ (n + 2) * r ^ n := by
        rw [pow_succ r n, pow_add r n 2]
        generalize r ^ n = a
        dsimp [r]
        nlinarith [sq_nonneg a]

theorem normalized_letter_square_budget
    (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n)
    (hcap : ∀ n : ℕ, v n ≤ (1 / 2 : ℝ) ^ (n + 1)) :
    Summable (fun n => v n ^ 2) ∧ ∑' n, v n ^ 2 < 1 := by
  have hg := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have he (n : ℕ) : ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 = (1 / 4 : ℝ) ^ n * (1 / 4) := calc
    _ = ((1 / 2 : ℝ) ^ 2) ^ (n + 1) := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm (n + 1) 2]
    _ = _ := by norm_num [pow_succ]
  have hmaj (n : ℕ) : v n ^ 2 ≤ (1 / 4 : ℝ) ^ n * (1 / 4) :=
    (pow_le_pow_left₀ (hv n) (hcap n) 2).trans_eq (he n)
  have hm := hg.summable.mul_right (1 / 4 : ℝ)
  have hs := Summable.of_nonneg_of_le (fun n => sq_nonneg (v n)) hmaj hm
  refine ⟨hs, (hs.tsum_le_tsum hmaj hm).trans_lt ?_⟩
  rw [tsum_mul_right, hg.tsum_eq]
  norm_num
```
