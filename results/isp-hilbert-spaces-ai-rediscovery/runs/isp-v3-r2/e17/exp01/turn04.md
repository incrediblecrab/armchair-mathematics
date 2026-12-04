```lean
open Filter Topology

theorem ternary_second_moment_of_dense_digit_bounds
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {S : Set H} (hS : Dense S) (A : ℕ → H →L[ℂ] H)
    (hA : ∀ n, ‖A n‖ ≤ 3) (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 0))
    (hdigit : ∀ v ∈ S, ∀ᶠ n in atTop,
      3 * ‖v‖ ^ 2 ≤ ‖A n v‖ ^ 2 ∧ ‖A n v‖ ^ 2 ≤ (3 + 6 * (q n) ^ 2) * ‖v‖ ^ 2) :
    ∀ x : H, Tendsto (fun n => ‖A n x‖ ^ 2) atTop (𝓝 (3 * ‖x‖ ^ 2)) := by
  have hthree : (0 : ℝ) ≤ 3 := by norm_num
  have hc (v : H) (hv : v ∈ S) :
      Tendsto (fun n => ‖A n v‖) atTop (𝓝 (Real.sqrt 3 * ‖v‖)) := by
    have hup : Tendsto (fun n => (3 + 6 * (q n) ^ 2) * ‖v‖ ^ 2) atTop
        (𝓝 ((3 + 6 * (0 : ℝ) ^ 2) * ‖v‖ ^ 2)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.mul (hq.pow 2))).mul_const _
    norm_num at hup
    have hs : Tendsto (fun n => ‖A n v‖ ^ 2) atTop (𝓝 (3 * ‖v‖ ^ 2)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        ((hdigit v hv).mono fun _ h => h.1) ((hdigit v hv).mono fun _ h => h.2)
    simpa only [Real.sqrt_mul hthree, Real.sqrt_sq (norm_nonneg _)] using hs.sqrt
  intro x
  suffices h : Tendsto (fun n => ‖A n x‖) atTop (𝓝 (Real.sqrt 3 * ‖x‖)) by
    simpa only [mul_pow, Real.sq_sqrt hthree] using h.pow 2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v, hv, hd⟩ := Metric.mem_closure_iff.mp (hS x) (ε / 12) (by positivity)
  rw [dist_eq_norm] at hd
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hc v hv)) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h₁ : |‖A n x‖ - ‖A n v‖| ≤ 3 * ‖x - v‖ := calc
    _ ≤ ‖A n x - A n v‖ := abs_norm_sub_norm_le _ _
    _ = ‖A n (x - v)‖ := by rw [map_sub]
    _ ≤ ‖A n‖ * ‖x - v‖ := (A n).le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right (hA n) (norm_nonneg _)
  have hsqrt : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt hthree]
  have h₂ : |Real.sqrt 3 * (‖x‖ - ‖v‖)| ≤ 2 * ‖x - v‖ := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hsqrt (abs_norm_sub_norm_le x v) (abs_nonneg _) (by norm_num)
  obtain ⟨hl₁, hu₁⟩ := abs_le.mp h₁
  obtain ⟨hl₂, hu₂⟩ := abs_le.mp h₂
  have ht := hN n hn
  rw [Real.dist_eq, abs_lt] at ht ⊢
  constructor <;> linarith [ht.1, ht.2]
```
