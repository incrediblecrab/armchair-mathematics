```lean
noncomputable def nmShellKernel (m n : ℕ) : ℝ :=
  ((m : ℝ)^2 + (n : ℝ)^2 - 1)⁻¹

noncomputable def nmShellRatio (t n : ℕ) : ℝ :=
  ((n : ℝ)^2 - (t : ℝ)^2) * nmShellKernel t n

noncomputable def nmShellEnergy (I : Finset ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ m ∈ I, ∑ n ∈ I, v m * v n * nmShellKernel m n

noncomputable def nmShellRow (I : Finset ℕ) (t : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ n ∈ I, v n * nmShellKernel t n

theorem nmShellDen_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    0 < (m : ℝ)^2 + (n : ℝ)^2 - 1 := by
  have a : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have b : (1 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [show (1 : ℝ) ≤ (m : ℝ)^2 from one_le_pow₀ a,
    show (1 : ℝ) ≤ (n : ℝ)^2 from one_le_pow₀ b]

theorem nmShellKernel_pivot {t m n : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    nmShellKernel m n =
      (2*(t : ℝ)^2 - 1) * nmShellKernel t m * nmShellKernel t n +
      nmShellRatio t m * nmShellRatio t n * nmShellKernel m n := by
  unfold nmShellRatio nmShellKernel
  field_simp [(nmShellDen_pos hm hn).ne', (nmShellDen_pos ht hm).ne',
    (nmShellDen_pos ht hn).ne'] <;> ring

theorem nmShellEnergy_pivot (I : Finset ℕ) (v : ℕ → ℝ) (t : ℕ)
    (hI : ∀ i ∈ I, 1 ≤ i) (ht : 1 ≤ t) :
    nmShellEnergy I v =
      (2*(t : ℝ)^2 - 1) * (nmShellRow I t v)^2 +
      nmShellEnergy I (fun n => v n * nmShellRatio t n) := by
  let c := 2*(t : ℝ)^2 - 1
  let a (n : ℕ) := v n * nmShellKernel t n
  let w (n : ℕ) := v n * nmShellRatio t n
  have hterm (m : ℕ) (hm : m ∈ I) (n : ℕ) (hn : n ∈ I) :
      v m * v n * nmShellKernel m n =
      (c * a m) * a n + w m * w n * nmShellKernel m n := by
    dsimp only [c, a, w]
    linear_combination (v m * v n) * nmShellKernel_pivot ht (hI m hm) (hI n hn)
  calc
    nmShellEnergy I v = ∑ m ∈ I, ∑ n ∈ I,
        ((c * a m) * a n + w m * w n * nmShellKernel m n) :=
      Finset.sum_congr rfl (fun m hm => Finset.sum_congr rfl (hterm m hm))
    _ = (∑ m ∈ I, (c * a m) * (∑ n ∈ I, a n)) + nmShellEnergy I w := by
      simp only [nmShellEnergy, Finset.mul_sum, Finset.sum_add_distrib]
    _ = c * (∑ n ∈ I, a n)^2 + nmShellEnergy I w := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring

theorem nmShellEnergy_nonneg (I : Finset ℕ) (v : ℕ → ℝ)
    (hI : ∀ i ∈ I, 1 ≤ i) : 0 ≤ nmShellEnergy I v := by
  classical
  induction I using Finset.induction_on generalizing v with
  | empty => simp [nmShellEnergy]
  | @insert t I ht ih =>
    have htp := hI t (Finset.mem_insert_self _ _)
    let w (n : ℕ) := v n * nmShellRatio t n
    have hw : w t = 0 := by simp [w, nmShellRatio]
    have hrem : nmShellEnergy (insert t I) w = nmShellEnergy I w := by
      simp [nmShellEnergy, Finset.sum_insert ht, hw]
    rw [nmShellEnergy_pivot (insert t I) v t hI htp]
    change 0 ≤ _ + nmShellEnergy (insert t I) w
    rw [hrem]
    exact add_nonneg
      (mul_nonneg (by linarith only [nmShellDen_pos htp htp]) (sq_nonneg _))
      (ih w (fun i hi => hI i (Finset.mem_insert_of_mem hi)))
```
