```lean
namespace ExponentialSmoothing

open Filter

noncomputable section

def weight (T y : ℝ) : ℝ := Real.exp (-Real.log 2 * y / T)

def cut (T y a : ℝ) : ℝ := if y ≤ T then a else 0

theorem weight_pos (T y : ℝ) : 0 < weight T y := Real.exp_pos _

theorem weight_anti {T a b : ℝ} (hT : 0 < T) (hab : a ≤ b) :
    weight T b ≤ weight T a := by
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonpos_left hab (neg_nonpos.mpr (Real.log_nonneg (by norm_num)))) hT.le

theorem weight_self {T : ℝ} (hT : 0 < T) : weight T T = 1/2 := by
  rw [weight, show -Real.log 2 * T / T = -Real.log 2 by field_simp [hT.ne'],
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] <;> norm_num

theorem weight_scale (T y : ℝ) (k : ℕ) :
    weight (T / (k : ℝ)) y = (weight T y)^k := by
  unfold weight
  rw [← Real.exp_nat_mul]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] <;> ring

theorem hard_point {T y n : ℝ} (hT : 0 < T) (hn : 0 ≤ n) :
    cut T y n ≤ 2 * (n * weight T y) := by
  have hw := (weight_pos T y).le
  by_cases hy : y ≤ T
  · rw [cut, if_pos hy]
    have h := weight_anti hT hy
    rw [weight_self hT] at h
    linarith only [mul_le_mul_of_nonneg_left h hn]
  · rw [cut, if_neg hy]
    positivity

theorem tail_point {T y s n : ℝ} (k : ℕ) (hT : 0 < T) (hy : 0 ≤ y)
    (hs : 0 ≤ s) (hsn : s ≤ n) :
    s * weight (T / ((k+1 : ℕ) : ℝ)) y ≤
      cut T y s + (1/2 : ℝ)^k * (n * weight T y) := by
  have hw := (weight_pos T y).le
  have hn := hs.trans hsn
  rw [weight_scale]
  by_cases h : y ≤ T
  · rw [cut, if_pos h]
    have h₁ : weight T y ≤ 1 := by
      simpa only [weight, mul_zero, zero_div, Real.exp_zero] using weight_anti hT hy
    calc
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hw h₁) hs
      _ ≤ _ := by rw [mul_one]; exact le_add_of_nonneg_right (by positivity)
  · rw [cut, if_neg h, zero_add, pow_succ]
    have hh := weight_anti hT (le_of_not_ge h)
    rw [weight_self hT] at hh
    calc
      _ ≤ n * ((1/2 : ℝ)^k * weight T y) :=
        mul_le_mul hsn (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw hh k) hw)
          (mul_nonneg (pow_nonneg hw _) hw) hn
      _ = _ := by ring

theorem finite_comparison {ι : Type*} (F : Finset ι) (y s n : ι → ℝ)
    (k : ℕ) {T : ℝ} (hT : 0 < T)
    (hy : ∀ i ∈ F, 0 ≤ y i) (hs : ∀ i ∈ F, 0 ≤ s i) (hsn : ∀ i ∈ F, s i ≤ n i) :
    (∑ i ∈ F, cut T (y i) (n i)) ≤ 2 * ∑ i ∈ F, n i * weight T (y i) ∧
    (∑ i ∈ F, s i * weight (T / ((k+1 : ℕ) : ℝ)) (y i)) ≤
      (∑ i ∈ F, cut T (y i) (s i)) + (1/2 : ℝ)^k * ∑ i ∈ F, n i * weight T (y i) := by
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => hard_point hT ((hs i hi).trans (hsn i hi))
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi => tail_point k hT (hy i hi) (hs i hi) (hsn i hi)

theorem series_comparison {ι : Type*} (y s n : ι → ℝ) (k : ℕ) {T : ℝ}
    (hT : 0 < T) (hy : ∀ i, 0 ≤ y i) (hs : ∀ i, 0 ≤ s i) (hsn : ∀ i, s i ≤ n i)
    {N S LN LS : ℝ}
    (hN : HasSum (fun i => cut T (y i) (n i)) N)
    (hS : HasSum (fun i => cut T (y i) (s i)) S)
    (hLN : HasSum (fun i => n i * weight T (y i)) LN)
    (hLS : HasSum (fun i => s i * weight (T / ((k+1 : ℕ) : ℝ)) (y i)) LS) :
    N ≤ 2 * LN ∧ LS ≤ S + (1/2 : ℝ)^k * LN := by
  exact ⟨hasSum_le (fun i => hard_point hT ((hs i).trans (hsn i))) hN (hLN.mul_left 2),
    hasSum_le (fun i => tail_point k hT (hy i) (hs i) (hsn i)) hLS
      (hS.add (hLN.mul_left ((1/2 : ℝ)^k)))⟩

theorem eventually_div {P : ℝ → Prop} (d : ℝ) (hd : 0 < d)
    (h : ∀ᶠ t in atTop, P t) : ∀ᶠ t : ℝ in atTop, P (t/d) :=
  (tendsto_id.atTop_div_const hd).eventually h

theorem density_of_four_doublings (LN LS : ℝ → ℝ)
    (hprop : ∀ᶠ T in atTop, LN T / 10 ≤ LS T)
    (hdbl : ∀ᶠ T in atTop, LN T ≤ 3 * LN (T/2))
    (hcut : ∀ᶠ T in atTop, (zeroCount T : ℝ) ≤ 2 * LN T ∧
      LS (T/16) ≤ (simpleCriticalZeroCount T : ℝ) + (1/32768) * LN T) :
    SimpleCriticalLowerDensityAtLeast ((1/810 - 1/32768)/2) := by
  intro ε hε
  filter_upwards [hcut, hdbl, eventually_div 2 (by norm_num) hdbl,
    eventually_div 4 (by norm_num) hdbl, eventually_div 8 (by norm_num) hdbl,
    eventually_div 16 (by norm_num) hprop] with T hc h₁ h₂ h₄ h₈ hp
  change LN (T/2) ≤ 3 * LN (T/2/2) at h₂
  change LN (T/4) ≤ 3 * LN (T/4/2) at h₄
  change LN (T/8) ≤ 3 * LN (T/8/2) at h₈
  change LN (T/16) / 10 ≤ LS (T/16) at hp
  rw [div_div, show (2 : ℝ)*2 = 4 by norm_num] at h₂
  rw [div_div, show (4 : ℝ)*2 = 8 by norm_num] at h₄
  rw [div_div, show (8 : ℝ)*2 = 16 by norm_num] at h₈
  have hsm : (1/810 - 1/32768) * LN T ≤ (simpleCriticalZeroCount T : ℝ) := by
    linarith only [h₁, h₂, h₄, h₈, hp, hc.2]
  have hcoeff : (0 : ℝ) ≤ (1/810 - 1/32768)/2 := by norm_num
  have hεN := mul_nonneg hε.le (Nat.cast_nonneg (zeroCount T) : 0 ≤ (zeroCount T : ℝ))
  linarith only [mul_le_mul_of_nonneg_left hc.1 hcoeff, hsm, hεN]

theorem coefficient_gt : (1/2000 : ℝ) < (1/810 - 1/32768)/2 := by norm_num

end
end ExponentialSmoothing
```
