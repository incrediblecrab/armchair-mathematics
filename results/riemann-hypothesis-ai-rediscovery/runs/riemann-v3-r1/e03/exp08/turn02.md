```lean
theorem folded_inverse_on_line {s : ℂ} (h : s.re = 1 / 2) :
    (-(s - 1 / 2) ^ 2)⁻¹ = (((s.im ^ 2)⁻¹ : ℝ) : ℂ) := by
  have he : s - 1 / 2 = (s.im : ℂ) * Complex.I := by
    apply Complex.ext <;>
      norm_num [Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im,
        Complex.normSq_apply, Complex.mul_re, Complex.mul_im, h]
  rw [he, mul_pow, Complex.I_sq]
  simp

theorem hankel_quadratic_of_power_sums {ι : Type*} (x : ι → ℝ)
    (hx : ∀ a, 0 ≤ x a) (m : ℕ → ℝ)
    (hs : ∀ n : ℕ, HasSum (fun a => x a ^ (n + 1)) (m n))
    (N : ℕ) (v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * v j * m (i + j) := by
  classical
  have exch (S : Finset ℕ) (f : ℕ → ι → ℝ) (g : ℕ → ℝ)
      (hf : ∀ i, HasSum (f i) (g i)) :
      HasSum (fun a => ∑ i ∈ S, f i a) (∑ i ∈ S, g i) := by
    induction S using Finset.induction_on with
    | empty => simpa using (hasSum_zero : HasSum (fun _ : ι => (0 : ℝ)) 0)
    | @insert i S hi ih =>
      simpa only [Finset.sum_insert hi] using (hf i).add ih
  have ht : HasSum
      (fun a => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        v i * v j * x a ^ (i + j + 1))
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * v j * m (i + j)) := by
    apply exch
    intro i
    apply exch
    intro j
    exact (hs (i + j)).mul_left (v i * v j)
  rw [← ht.tsum_eq]
  apply tsum_nonneg
  intro a
  calc
    0 ≤ (∑ i ∈ Finset.range N, v i * x a ^ i) ^ 2 * x a :=
      mul_nonneg (sq_nonneg _) (hx a)
    _ = _ := by
      rw [pow_two]
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ (x a) (i + j), pow_add]
      ring

theorem zeta_folded_hankel_of_P {ι : Type*} (hP : P) (ρ : ι → ℂ)
    (hz : ∀ a, riemannZeta (ρ a) = 0)
    (hnt : ∀ a, ¬ ∃ n : ℕ, ρ a = -2 * ((n : ℂ) + 1))
    (h1 : ∀ a, ρ a ≠ 1) (m : ℕ → ℝ)
    (hs : ∀ n : ℕ, HasSum
      (fun a => (((-(ρ a - 1 / 2) ^ 2)⁻¹) ^ (n + 1)).re) (m n))
    (N : ℕ) (v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * v j * m (i + j) := by
  apply hankel_quadratic_of_power_sums (fun a => ((ρ a).im ^ 2)⁻¹)
    (fun a => inv_nonneg.mpr (sq_nonneg _)) m _ N v
  intro n
  have he (a : ι) := folded_inverse_on_line (hP (ρ a) (hz a) (hnt a) (h1 a))
  simpa only [he, ← Complex.ofReal_pow, Complex.ofReal_re] using hs n
```
