```lean
/-- Uniform error for the coprime prime row at every cutoff `r ≤ n ≤ M`.
The hypotheses are the scalar prime-sum bounds; the conclusion accounts for
both the integer cutoff `n / r` and the omission of primes dividing `r`. -/
theorem selberg_uniform_prefix_row_error
    (hupper : ∀ m K : ℕ, 1 ≤ m → 1 ≤ K →
      (∑ p ∈ (Finset.range (m+1)).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) - 1)) ≤
        (K : ℝ) + (1 + 1 / (K : ℝ))^2 *
          Real.log (((K : ℝ) + 1) * (m : ℝ)))
    (hlower : ∀ m r K : ℕ, 1 ≤ m → 1 ≤ r → 1 ≤ K →
      Real.log (m : ℝ) - 1 - (K : ℝ) - Real.log (r : ℝ) / (K : ℝ) ≤
        ∑ p ∈ ((Finset.range (m+1)).filter Nat.Prime).filter (fun p => ¬ p ∣ r),
          Real.log (p : ℝ) / ((p : ℝ) - 1))
    {M n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (hnM : n ≤ M) :
    |(∑ p ∈ ((Finset.range (n/r+1)).filter Nat.Prime).filter (fun p => ¬ p ∣ r),
        Real.log (p : ℝ) / ((p : ℝ) - 1)) -
        (Real.log (n : ℝ) - Real.log (r : ℝ))| ≤
      5 * (Real.sqrt (Real.log (M : ℝ)) + 1) := by
  classical
  let m := n / r
  let s := Real.sqrt (Real.log (M : ℝ))
  let K := ⌊s⌋₊ + 1
  let primes (t : ℕ) := (Finset.range (t+1)).filter Nat.Prime
  let F (p : ℕ) := Real.log (p : ℝ) / ((p : ℝ) - 1)
  let P := ∑ p ∈ (primes m).filter (fun p => ¬ p ∣ r), F p
  change |P - (Real.log (n : ℝ) - Real.log (r : ℝ))| ≤ 5 * (s + 1)

  have hrpos : 0 < r := by omega
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hrpos).2 (by simpa using hrn)
  have hmn : m ≤ n := Nat.div_le_self n r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hr.trans hrn)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast ((hr.trans hrn).trans hnM)
  have hr' : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one hr1
  have hm' : 0 < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1
  have hn' : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1

  have he : n % r + r * m = n := Nat.mod_add_div n r
  have hrem : n % r < r := Nat.mod_lt _ hrpos
  have hrle : r ≤ r * m := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left r hm
  have hleft : r * m ≤ n := by omega
  have hright : n ≤ 2 * (r * m) := by omega
  have hlog₁ := Real.log_le_log (mul_pos hr' hm')
    (show (r : ℝ) * (m : ℝ) ≤ (n : ℝ) by exact_mod_cast hleft)
  have hlog₂ := Real.log_le_log hn'
    (show (n : ℝ) ≤ 2 * ((r : ℝ) * (m : ℝ)) by exact_mod_cast hright)
  rw [Real.log_mul hr'.ne' hm'.ne'] at hlog₁
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (mul_pos hr' hm').ne',
    Real.log_mul hr'.ne' hm'.ne'] at hlog₂

  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₂ : s^2 = Real.log (M : ℝ) := Real.sq_sqrt (Real.log_nonneg hM1)
  have hKn : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hKn
  have hK : 0 < (K : ℝ) := lt_of_lt_of_le zero_lt_one hK1
  have hKdef : (K : ℝ) = (⌊s⌋₊ : ℝ) + 1 := by simp [K]
  have hsK : s ≤ (K : ℝ) := by rw [hKdef]; exact (Nat.lt_floor_add_one s).le
  have hKs : (K : ℝ) ≤ s + 1 := by rw [hKdef]; linarith only [Nat.floor_le hs]
  have hquot (u : ℕ) (hu : 0 < (u : ℝ)) (huM : u ≤ M) :
      Real.log (u : ℝ) / (K : ℝ) ≤ s := by
    apply (div_le_iff₀ hK).2
    have h := Real.log_le_log hu (show (u : ℝ) ≤ (M : ℝ) by exact_mod_cast huM)
    nlinarith only [h, hs₂, mul_le_mul_of_nonneg_left hsK hs]

  have hsub : P ≤ ∑ p ∈ primes m, F p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro p hp _
    have hp' : Nat.Prime p := (Finset.mem_filter.mp
      (show p ∈ (Finset.range (m+1)).filter Nat.Prime from hp)).2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_lt.le
    exact div_nonneg (Real.log_nonneg hp1) (sub_nonneg.mpr hp1)
  have hlo : Real.log (m : ℝ) - 1 - (K : ℝ) - Real.log (r : ℝ) / (K : ℝ) ≤ P :=
    hlower m r K hm hr hKn
  have hhi : P ≤ (K : ℝ) + (1 + 1 / (K : ℝ))^2 *
      Real.log (((K : ℝ) + 1) * (m : ℝ)) :=
    hsub.trans (hupper m K hm hKn)
  have hu : 1 / (K : ℝ) ≤ 1 := (div_le_iff₀ hK).2 (by simpa using hK1)
  have hu₀ : 0 ≤ 1 / (K : ℝ) := by positivity
  have hfactor : (1 + 1 / (K : ℝ))^2 ≤ 1 + 3 / (K : ℝ) := by
    rw [show (3 : ℝ) / (K : ℝ) = 3 * (1 / (K : ℝ)) by ring]
    nlinarith only [mul_nonneg hu₀ (sub_nonneg.mpr hu)]
  have hKp : 0 < (K : ℝ) + 1 := by positivity
  have hLK : Real.log ((K : ℝ) + 1) ≤ (K : ℝ) := by
    linarith only [Real.log_le_sub_one_of_pos hKp]
  have hprod : 0 ≤ Real.log ((K : ℝ) + 1) + Real.log (m : ℝ) :=
    add_nonneg (Real.log_nonneg (by linarith only [hK1])) (Real.log_nonneg hm1)
  rw [Real.log_mul hKp.ne' hm'.ne'] at hhi
  have hhi' : P ≤ 2 * (K : ℝ) + 3 + Real.log (m : ℝ) +
      3 * (Real.log (m : ℝ) / (K : ℝ)) := by
    calc
      _ ≤ _ := hhi
      _ ≤ (K : ℝ) + (1 + 3 / (K : ℝ)) * ((K : ℝ) + Real.log (m : ℝ)) :=
        add_le_add le_rfl (mul_le_mul hfactor (add_le_add hLK le_rfl) hprod (by positivity))
      _ = _ := by field_simp [hK.ne'] <;> ring

  apply abs_le.mpr
  constructor
  · linarith only [hlo, hlog₂, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
      hquot r hr' (hrn.trans hnM), hKs, hs]
  · linarith only [hhi', hlog₁, hquot m hm' (hmn.trans hnM), hKs]
```
