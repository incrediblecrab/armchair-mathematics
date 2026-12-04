```lean
def scHitBound : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | 0, _+1 => 1
  | _+1, 0 => 0
  | m+1, r+1 => scHitBound m r + scHitBound m (r+2)

noncomputable def scSurvival (m r : ℕ) : ℝ :=
  (scHitBound m r : ℝ) / (2 : ℝ)^m

theorem scHitBound_total (m r : ℕ) : scHitBound m r ≤ 2^m := by
  induction m generalizing r with
  | zero => cases r <;> simp [scHitBound]
  | succ m ih =>
    cases r with
    | zero => simp [scHitBound]
    | succ r =>
      simpa only [scHitBound, pow_succ, mul_two] using
        Nat.add_le_add (ih r) (ih (r+2))

theorem scSurvival_le_one (m r : ℕ) : scSurvival m r ≤ 1 := by
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^m)).2
  rw [one_mul]
  exact_mod_cast scHitBound_total m r

theorem scSurvival_step (m r : ℕ) :
    scSurvival (m+1) (r+1) = (scSurvival m r + scSurvival m (r+2))/2 := by
  simp only [scSurvival, scHitBound, Nat.cast_add, pow_succ]
  field_simp <;> ring

-- A quadratic barrier for the target-count recurrence gives concentration
-- at arbitrary deficits without an asymptotic binomial-coefficient lemma.
theorem scParabolicBarrier (L m : ℕ) : ∀ r : ℕ, m ≤ L^2 → r ≤ L →
    (L : ℝ)^2 * scSurvival m r + (m : ℝ) + (r : ℝ)^2 ≤
      (L : ℝ)^2 + 2*(L : ℝ)*(r : ℝ) := by
  induction m with
  | zero =>
    intro r _ hr
    have h := mul_le_mul_of_nonneg_left (scSurvival_le_one 0 r) (sq_nonneg (L : ℝ))
    have hr' : (r : ℝ) ≤ L := by exact_mod_cast hr
    have hq := mul_nonneg (show 0 ≤ (r : ℝ) by positivity) (sub_nonneg.mpr hr')
    simp only [Nat.cast_zero, add_zero]
    nlinarith only [h, hq, sq_nonneg (r : ℝ)]
  | succ m ih =>
    intro r hm hr
    have ht : ((m+1 : ℕ) : ℝ) ≤ (L : ℝ)^2 := by exact_mod_cast hm
    by_cases h : r = L
    · subst r
      have hb := mul_le_mul_of_nonneg_left (scSurvival_le_one (m+1) L) (sq_nonneg (L : ℝ))
      linarith only [ht, hb]
    · cases r with
      | zero => simpa [scSurvival, scHitBound] using ht
      | succ r =>
        have hlo := ih r (by omega) (by omega)
        have hhi := ih (r+2) (by omega) (by omega)
        rw [scSurvival_step]
        push_cast at hhi ⊢
        linarith only [hlo, hhi]

theorem scSquareConcentration (L r : ℕ) (hL : 0 < L) (hr : r ≤ L) :
    (L : ℝ) * scSurvival (L^2) r ≤ 2 * (r : ℝ) := by
  have h := scParabolicBarrier L (L^2) r le_rfl hr
  push_cast at h
  have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
  apply (mul_le_mul_iff_right₀ hL').mp
  nlinarith only [h, sq_nonneg (r : ℝ)]
```
