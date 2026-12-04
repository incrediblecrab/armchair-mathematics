```lean
namespace HalvingAction

theorem log_cost {r u w : ℝ → ℝ} {a b g : ℝ} (hab : a ≤ b)
    (hr : ∀ t ∈ uIcc a b, 0 < r t)
    (hu : ∀ t ∈ uIcc a b, HasDerivAt r (u t) t)
    (cu : ContinuousOn u (uIcc a b)) (cw : ContinuousOn w (uIcc a b))
    (hw : ∀ t ∈ Icc a b, u t ^ 2 + (g / r t) ^ 2 ≤ w t) :
    2 * |g| * Real.log (r a / r b) ≤ ∫ t in a..b, w t := by
  have cr : ContinuousOn r (uIcc a b) :=
    fun t ht => (hu t ht).continuousAt.continuousWithinAt
  have cc : ContinuousOn (fun t => 2 * |g| * (-(u t / r t))) (uIcc a b) :=
    continuousOn_const.mul (cu.div cr (fun t ht => (hr t ht).ne')).neg
  rw [← CircleCascade.compression_integral hr hu cu, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab cc.intervalIntegrable cw.intervalIntegrable
  intro t ht
  calc
    2 * |g| * (-(u t / r t)) ≤ u t ^ 2 + (|g| / r t) ^ 2 := by
      simp only [div_eq_mul_inv]
      nlinarith only [sq_nonneg (u t + |g| * (r t)⁻¹)]
    _ = u t ^ 2 + (g / r t) ^ 2 := by simp only [div_pow, sq_abs]
    _ ≤ w t := hw t ht

theorem hit_cost {r u w : ℝ → ℝ} {T s g : ℝ} (n : ℕ) (hs : s ∈ Icc 0 T)
    (hr : ∀ t ∈ Icc 0 T, 0 < r t)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt r (u t) t)
    (cu : ContinuousOn u (Icc 0 T)) (cw : ContinuousOn w (Icc 0 T))
    (hw : ∀ t ∈ Icc 0 T, u t ^ 2 + (g / r t) ^ 2 ≤ w t)
    (hit : (2 : ℝ) ^ n * r s ≤ r 0) :
    2 * Real.log 2 * |g| * (n : ℝ) ≤ ∫ t in 0..T, w t := by
  have hpre : uIcc 0 s ⊆ Icc 0 T := by
    rw [uIcc_of_le hs.1]
    exact Icc_subset_Icc le_rfl hs.2
  have hpost : uIcc s T ⊆ Icc 0 T := by
    rw [uIcc_of_le hs.2]
    exact Icc_subset_Icc hs.1 le_rfl
  have hcost := log_cost (g := g) hs.1
    (fun t ht => hr t (hpre ht)) (fun t ht => hu t (hpre ht))
    (cu.mono hpre) (cw.mono hpre)
    (fun t ht => hw t ⟨ht.1, ht.2.trans hs.2⟩)
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ n)
    ((le_div_iff₀ (hr s hs)).2 hit)
  rw [Real.log_pow] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * |g| by positivity)
  have htail : 0 ≤ ∫ t in s..T, w t := by
    apply intervalIntegral.integral_nonneg hs.2
    intro t ht
    exact (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hw t ⟨hs.1.trans ht.1, ht.2⟩)
  have hadd : (∫ t in 0..s, w t) + (∫ t in s..T, w t) = ∫ t in 0..T, w t :=
    intervalIntegral.integral_add_adjacent_intervals
      (cw.mono hpre).intervalIntegrable (cw.mono hpost).intervalIntegrable
  linarith only [hm, hcost, htail, hadd]

theorem capped_charge {A : Type*} (H : ℕ → Set A) (q W : A → ℝ)
    (hW : ∀ a, 0 ≤ W a)
    (hit : ∀ j a, a ∈ H j → q a * (↑(j+1) : ℝ) ≤ W a) (N : ℕ) (a : A) :
    (∑ j ∈ Finset.range N, (H j).indicator q a) ≤ W a := by
  classical
  by_cases hq : 0 ≤ q a
  · induction N with
    | zero => simpa using hW a
    | succ n ih =>
      by_cases ha : a ∈ H n
      · calc
          _ ≤ ∑ _j ∈ Finset.range (n+1), q a := by
            apply Finset.sum_le_sum
            intro j _
            by_cases hj : a ∈ H j <;> simp [hj, hq]
          _ = q a * (↑(n+1) : ℝ) := by simp [mul_comm]
          _ ≤ W a := hit n a ha
      · simpa [Finset.sum_range_succ, ha] using ih
  · apply le_trans _ (hW a)
    apply Finset.sum_nonpos
    intro j _
    by_cases hj : a ∈ H j <;> simp [hj, le_of_not_ge hq]

end HalvingAction

#check lintegral_tsum
#check ENNReal.tsum_le_of_sum_range_le
#check ENNReal.ofReal_sum_of_nonneg
#check ofReal_integral_eq_lintegral_ofReal
#check MeasurePreserving.lintegral_comp
#check lintegral_lintegral_swap
#check lintegral_indicator
#check lintegral_const_mul
#check IsCompact.isClosed_proj
```
