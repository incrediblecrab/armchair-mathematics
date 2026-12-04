```lean
open scoped BigOperators

theorem dyadic_two_endpoint_sum (m : ℕ) (f : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i < m, min ((i : ℝ) + 1) (((m - 1 - i : ℕ) : ℝ) + 1) * ‖f i‖ ≤ B) :
    ‖∑ i ∈ Finset.range m, f i‖ ≤
      (2 * B) * ∑ i ∈ Finset.range m, 1 / ((i : ℝ) + 1) := by
  let u (i : ℕ) := 1 / ((i : ℝ) + 1)
  have point (i : ℕ) (hi : i < m) : ‖f i‖ ≤ B * (u i + u (m - 1 - i)) := by
    let a := (i : ℝ) + 1
    let b := ((m - 1 - i : ℕ) : ℝ) + 1
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := by dsimp [b]; positivity
    have h : min a b * ‖f i‖ ≤ B := hf i hi
    change ‖f i‖ ≤ B * (1/a + 1/b)
    rw [mul_add]
    simp only [one_div, ← div_eq_mul_inv]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, mul_comm] at h
      linarith only [(le_div_iff₀ ha).2 h, div_nonneg hB hb.le]
    · rw [min_eq_right hba, mul_comm] at h
      linarith only [(le_div_iff₀ hb).2 h, div_nonneg hB ha.le]
  have rev : (∑ i ∈ Finset.range m, u (m - 1 - i)) = ∑ i ∈ Finset.range m, u i := by
    first | exact Finset.sum_range_reflect u m | exact?
  calc
    _ ≤ ∑ i ∈ Finset.range m, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range m, B * (u i + u (m - 1 - i)) :=
      Finset.sum_le_sum (fun i hi => point i (Finset.mem_range.mp hi))
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, rev]; dsimp [u]; ring

theorem dyadic_shell_harmonic (n : ℕ) :
    ∑ d ∈ Finset.range (n+1), 1 / ((d : ℝ)+1) ≤ 1 + Real.log ((n : ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h₁ : 0 < (n : ℝ)+1 := by positivity
    have h₂ : 0 < (n : ℝ)+1+1 := by positivity
    have h := Real.log_le_sub_one_of_pos (div_pos h₁ h₂)
    rw [Real.log_div h₁.ne' h₂.ne',
      show ((n : ℝ)+1)/((n : ℝ)+1+1)-1 = -(1/((n : ℝ)+1+1)) by
        field_simp [h₂.ne'] <;> ring] at h
    linarith only [ih, h]

theorem dyadic_sample_shell_sum (g : ℕ → ℂ) (j : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ n : ℕ, 2^j < n → n < 2*2^j →
      min ((n : ℝ) - (2 : ℝ)^j) (2*(2 : ℝ)^j - (n : ℝ)) * ‖g n‖ ≤ B) :
    ‖∑ i ∈ Finset.range (2^j-1), g (2^j+i+1)‖ ≤
      2 * B * (1 + (j : ℝ) * Real.log 2) := by
  let A : ℕ := 2^j
  let m := A-1
  have hA : 0 < A := pow_pos (by decide : 0 < (2 : ℕ)) j
  have hm : m+1 = A := by dsimp [m]; omega
  have hc : (A : ℝ) = (2 : ℝ)^j := by simp [A]
  have hmc : (m : ℝ)+1 = (2 : ℝ)^j := by
    rw [← hc]
    exact_mod_cast hm
  have hpt (i : ℕ) (hi : i < m) :
      min ((i : ℝ)+1) (((m-1-i : ℕ) : ℝ)+1) * ‖g (A+i+1)‖ ≤ B := by
    have h₁ : A < A+i+1 := by omega
    have h₂ : A+i+1 < 2*A := by omega
    have h := hg (A+i+1) h₁ h₂
    have he : (m-1-i+1) + (A+i+1) = 2*A := by omega
    have he' := congrArg (fun t : ℕ => (t : ℝ)) he
    push_cast at he' h
    rw [← hc] at h
    have hl : (A : ℝ)+i+1-A = (i : ℝ)+1 := by ring
    have hr : 2*(A : ℝ)-((A : ℝ)+i+1) = ((m-1-i : ℕ) : ℝ)+1 := by
      linarith only [he']
    simpa only [hl, hr] using h
  have H := dyadic_two_endpoint_sum m (fun i => g (A+i+1)) hB hpt
  have hh := dyadic_shell_harmonic m
  rw [Finset.sum_range_succ, hmc, Real.log_pow] at hh
  exact H.trans (mul_le_mul_of_nonneg_left
    (by linarith only [hh, show 0 ≤ 1 / ((2 : ℝ)^j) by positivity])
    (by positivity))

theorem dyadic_sample_block_split (g : ℕ → ℂ) (j : ℕ) :
    (∑ n ∈ Finset.range (2^(j+1)), g (n+1)) =
      (∑ n ∈ Finset.range (2^j), g (n+1)) +
        (∑ i ∈ Finset.range (2^j-1), g (2^j+i+1)) + g (2^(j+1)) := by
  let A : ℕ := 2^j
  have hp : 0 < A := pow_pos (by decide : 0 < (2 : ℕ)) j
  have he : (2 : ℕ)^(j+1) = A+(A-1)+1 := by
    rw [pow_succ]
    change A*2 = _
    omega
  rw [he, Finset.sum_range_succ, Finset.sum_range_add]

theorem dyadic_sample_remove_resonances (g : ℕ → ℂ) {C r : ℝ} (hC : 0 ≤ C)
    (hr : 1 < r)
    (hg : ∀ j n : ℕ, 2^j < n → n < 2*2^j →
      min ((n : ℝ) - (2 : ℝ)^j) (2*(2 : ℝ)^j - (n : ℝ)) * ‖g n‖ ≤ C*r^j)
    (J : ℕ) :
    ‖(∑ n ∈ Finset.range (2^J), g (n+1)) -
      ∑ j ∈ Finset.range (J+1), g (2^j)‖ ≤
      2*C*(1+(J : ℝ)*Real.log 2) * r^J / (r-1) := by
  let T (j : ℕ) := ∑ n ∈ Finset.range (2^j), g (n+1)
  let R (j : ℕ) := ∑ i ∈ Finset.range (j+1), g (2^i)
  let Q (j : ℕ) := ∑ i ∈ Finset.range (2^j-1), g (2^j+i+1)
  let b (j : ℕ) := 2 * (C*r^j) * (1+(j : ℝ)*Real.log 2)
  have hr₀ : 0 ≤ r := by linarith
  have hq (j : ℕ) : ‖Q j‖ ≤ b j :=
    dyadic_sample_shell_sum g j (mul_nonneg hC (pow_nonneg hr₀ j)) (hg j)
  have hsum (j : ℕ) : ‖T j - R j‖ ≤ ∑ i ∈ Finset.range j, b i := by
    induction j with
    | zero => simp [T, R]
    | succ j ih =>
      have ht : T (j+1) = T j + Q j + g (2^(j+1)) := dyadic_sample_block_split g j
      have hR : R (j+1) = R j + g (2^(j+1)) := Finset.sum_range_succ _ _
      rw [ht, hR, Finset.sum_range_succ,
        show T j + Q j + g (2^(j+1)) - (R j + g (2^(j+1))) =
          (T j - R j) + Q j by abel]
      exact (norm_add_le _ _).trans (add_le_add ih (hq j))
  let D := 2*C*(1+(J : ℝ)*Real.log 2)
  have hL : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  calc
    _ ≤ ∑ j ∈ Finset.range J, b j := hsum J
    _ ≤ ∑ j ∈ Finset.range J, D*r^j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : (j : ℝ) ≤ J := by exact_mod_cast (Finset.mem_range.mp hj).le
      calc
        b j ≤ 2*(C*r^j)*(1+(J : ℝ)*Real.log 2) :=
          mul_le_mul_of_nonneg_left
            (by linarith only [mul_le_mul_of_nonneg_right hj' hL]) (by positivity)
        _ = _ := by dsimp [D]; ring
    _ = D * ∑ j ∈ Finset.range J, r^j := (Finset.mul_sum ..).symm
    _ ≤ D * r^J / (r-1) := by
      apply (le_div_iff₀ (sub_pos.mpr hr)).2
      rw [mul_assoc, geom_sum_mul]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hD
```
