```lean
namespace DemandGrid

def Fine (n : ℕ) (c : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ e < n, ∀ k : ℕ, (k + 1) * 6^(e+1) ≤ 6^n →
    F ((6*k+1)*6^e) ≤ F (6*k*6^e) - c * (6:ℝ)^e

theorem same_level_gap (e i j : ℕ) (h : i < j) :
    (6*i+1)*6^e + 5*6^e ≤ (6*j)*6^e := by
  calc
    _ = (6*i+6)*6^e := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem grid_bound (n : ℕ) (c : ℝ) (F : ℕ → ℝ)
    (hu : ∀ j < 6^n, F (j+1) ≤ F j + 1) (hf : Fine n c F)
    (e : ℕ) (he : e ≤ n) (k : ℕ) (hk : (k+1)*6^e ≤ 6^n) :
    F ((k+1)*6^e) ≤ F (k*6^e) + (1+c)*(5:ℝ)^e - c*(6:ℝ)^e := by
  induction e generalizing k with
  | zero =>
    simp only [pow_zero, Nat.mul_one] at hk
    have H := hu k (by omega)
    simp only [pow_zero, Nat.mul_one, mul_one]
    linarith
  | succ e ih =>
    have rightEnd : (6*k+6)*6^e = (k+1)*6^(e+1) := by rw [pow_succ]; ring
    have leftEnd : 6*k*6^e = k*6^(e+1) := by rw [pow_succ]; ring
    have small (i : ℕ) (hi : i < 6) :
        F ((6*k+i+1)*6^e) ≤ F ((6*k+i)*6^e) + (1+c)*(5:ℝ)^e - c*(6:ℝ)^e := by
      apply ih (by omega)
      refine le_trans (Nat.mul_le_mul_right _ (show 6*k+i+1 ≤ 6*k+6 by omega)) ?_
      rwa [rightEnd]
    have h₀ := hf e (by omega) k hk
    have h₁ := small 1 (by decide)
    have h₂ := small 2 (by decide)
    have h₃ := small 3 (by decide)
    have h₄ := small 4 (by decide)
    have h₅ := small 5 (by decide)
    simp only [Nat.add_assoc, Nat.reduceAdd] at h₁ h₂ h₃ h₄ h₅
    rw [← rightEnd, ← leftEnd, pow_succ (5:ℝ), pow_succ (6:ℝ)]
    linarith only [h₀, h₁, h₂, h₃, h₄, h₅]

theorem root_obstruction (n : ℕ) (c : ℝ) (F : ℕ → ℝ)
    (hu : ∀ j < 6^n, F (j+1) ≤ F j + 1) (hf : Fine n c F)
    (hr : F 0 ≤ F (6^n) - c*(6:ℝ)^n) :
    2*c*(6:ℝ)^n ≤ (1+c)*(5:ℝ)^n := by
  have H := grid_bound n c F hu hf n (by rfl) 0 (by simp)
  simp only [zero_add, one_mul, zero_mul] at H
  linarith

theorem bad_depth (c : ℝ) (hc : 0 < c) :
    ∃ n : ℕ, ¬ ∃ F : ℕ → ℝ,
      (∀ j < 6^n, F (j+1) ≤ F j + 1) ∧ Fine n c F ∧
        F 0 ≤ F (6^n) - c*(6:ℝ)^n := by
  have B (n : ℕ) : ((n:ℝ)+5)*(5:ℝ)^n ≤ 5*(6:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h := mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ 6 by norm_num)
      rw [Nat.cast_succ, pow_succ, pow_succ]
      nlinarith only [h, mul_nonneg (show (0:ℝ) ≤ (n:ℝ) by positivity)
        (show (0:ℝ) ≤ (5:ℝ)^n by positivity)]
  obtain ⟨n, hn⟩ := exists_nat_gt (5*(1+c)/(2*c))
  refine ⟨n, ?_⟩
  rintro ⟨F, hu, hf, hr⟩
  have H := root_obstruction n c F hu hf hr
  have h₁ := mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity : 0 < 2*c)).mp hn)
    (show (0:ℝ) < (5:ℝ)^n by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (B n) (show 0 ≤ 2*c by positivity)
  nlinarith only [H, h₁, h₂, mul_pos hc (show (0:ℝ) < (5:ℝ)^n by positivity)]

end DemandGrid
```
