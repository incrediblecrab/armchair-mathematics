```lean
theorem cayley_tail_bound (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j)
    {r R : ℝ} (hR : 0 < R) (hrR : r ≤ R) {w : ℂ} (hw : ‖w‖ ≤ r)
    (hs : Summable (fun j : ℕ => c j * R ^ j)) (k : ℕ) :
    ‖(∑' j : ℕ, (c j : ℂ) * w ^ j) -
      ∑ j ∈ Finset.range k, (c j : ℂ) * w ^ j‖ ≤
      (r / R) ^ k * ((∑' j : ℕ, c j * R ^ j) -
        ∑ j ∈ Finset.range k, c j * R ^ j) := by
  let f (j : ℕ) : ℂ := (c j : ℂ) * w ^ j
  let g (j : ℕ) : ℝ := c j * R ^ j
  change Summable g at hs
  change ‖(∑' j, f j) - ∑ j ∈ Finset.range k, f j‖ ≤
    (r / R) ^ k * ((∑' j, g j) - ∑ j ∈ Finset.range k, g j)
  have ht (n d : ℕ) : ‖f (n + d)‖ ≤ (r / R) ^ d * g (n + d) := by
    calc
      ‖f (n + d)‖ = c (n + d) * (‖w‖ ^ n * ‖w‖ ^ d) := by
        simp [f, norm_pow, pow_add, Real.norm_eq_abs, abs_of_nonneg (hc _)]
      _ ≤ c (n + d) * (R ^ n * r ^ d) := by
        apply mul_le_mul_of_nonneg_left _ (hc _)
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hw.trans hrR) n)
          (pow_le_pow_left₀ (norm_nonneg _) hw d) (by positivity) (by positivity)
      _ = (r / R) ^ d * g (n + d) := by
        dsimp only [g]
        rw [div_pow, pow_add]
        field_simp [hR.ne']
  have hf : Summable f := hs.of_norm_bounded (fun n => by simpa using ht n 0)
  have hgk : Summable (fun n : ℕ => g (n + k)) := (summable_nat_add_iff k).mpr hs
  have hb := hgk.mul_left ((r / R) ^ k)
  have hn : Summable (fun n : ℕ => ‖f (n + k)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ht n k) hb
  rw [← hf.sum_add_tsum_nat_add k, ← hs.sum_add_tsum_nat_add k]
  simp only [add_sub_cancel_left]
  calc
    ‖∑' n : ℕ, f (n + k)‖ ≤ ∑' n : ℕ, ‖f (n + k)‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' n : ℕ, (r / R) ^ k * g (n + k) := hn.tsum_le_tsum (fun n => ht n k) hb
    _ = _ := tsum_mul_left

theorem cayley_nonzero_of_real_sum_lt_two (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hc0 : c 0 = 1) {R : ℝ} (hR : 0 < R)
    (hs : Summable (fun j : ℕ => c j * R ^ j))
    (hsmall : (∑' j : ℕ, c j * R ^ j) < 2)
    {w : ℂ} (hw : ‖w‖ ≤ R) :
    (∑' j : ℕ, (c j : ℂ) * w ^ j) ≠ 0 := by
  intro hz
  have h := cayley_tail_bound c hc hR le_rfl hw hs 1
  have h' : (1 : ℝ) ≤ (∑' j : ℕ, c j * R ^ j) - 1 := by
    simpa [hz, hc0, hR.ne'] using h
  linarith

#check (by first | exact @completedRiemannZeta_eq | exact True.intro)
#check (by first | exact @differentiable_completedRiemannZeta₀ | exact True.intro)
#check (by first | exact @Complex.Gammaℝ_def | exact True.intro)
#check (by first | exact @riemannZeta_six | exact True.intro)
#check (by first | exact @Real.pi_lt_d2 | exact True.intro)
example (s : ℂ) : ∃ t : ℂ, completedRiemannZeta₀ s = t := by
  unfold completedRiemannZeta₀
  first | unfold HurwitzZeta.completedHurwitzZetaEven₀ | skip
  trace_state
  first | unfold WeakFEPair.Λ₀ | unfold StrongFEPair.Λ | skip
  trace_state
  exact ⟨_, rfl⟩
```
