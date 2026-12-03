```lean
open Set MeasureTheory
open scoped Interval

namespace FiniteRestart

theorem cubic_tail {a : ℝ} (ha : 0 ≤ a) :
    (∫ t : ℝ in Ioi a, 1 / (1 + t)^3) = 1 / (2 * (1+a)^2) := by
  let F := (Ioi (1+a)).indicator (fun x : ℝ => x ^ (-(3 : ℝ)))
  have heq : (Ioi a).indicator (fun t : ℝ => 1 / (1+t)^3) =
      fun t => F (1+t) := by
    funext t
    by_cases ht : a < t
    · have ht' : 1+a < 1+t := by linarith
      simp only [F, indicator_of_mem (mem_Ioi.mpr ht), indicator_of_mem (mem_Ioi.mpr ht')]
      rw [Real.rpow_neg (by linarith), Real.rpow_ofNat, one_div]
    · have ht' : ¬ 1+a < 1+t := by linarith
      simp [F, ht, ht', Set.mem_Ioi]
  calc
    _ = ∫ t : ℝ, F (1+t) := by rw [← integral_indicator measurableSet_Ioi, heq]
    _ = ∫ t : ℝ, F t := by
      first | exact integral_add_left_eq_self F (1 : ℝ)
            | exact integral_add_right_eq_self F (1 : ℝ)
            | exact?
    _ = _ := by
      dsimp only [F]
      rw [integral_indicator measurableSet_Ioi,
        integral_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) (by linarith),
        show -(3 : ℝ)+1 = -2 by norm_num, Real.rpow_neg (by linarith), Real.rpow_ofNat]
      field_simp [show 1+a ≠ 0 by linarith] <;> ring

theorem dissipation_slice {G : ℝ → ℝ} {D H : ℝ} (hH : 0 < H)
    (hc : ContinuousOn G (Icc H (2 * H)))
    (hbudget : (∫ t in H..2 * H, G t) ≤ D) :
    ∃ a ∈ Icc H (2 * H), G a ≤ D / H := by
  have hh : H ≤ 2 * H := by linarith
  obtain ⟨a, ha, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hh) hc
  have hi : IntervalIntegrable G volume H (2 * H) :=
    (show ContinuousOn G (uIcc H (2 * H)) by
      rwa [uIcc_of_le hh]).intervalIntegrable
  refine ⟨a, ha, (le_div_iff₀ hH).2 ?_⟩
  calc
    G a * H = ∫ _t in H..2 * H, G a := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ ∫ t in H..2 * H, G t :=
      intervalIntegral.integral_mono_on hh intervalIntegrable_const hi
        (fun t ht => hmin ht)
    _ ≤ D := hbudget

theorem small_restart_slice {G Q T : ℝ → ℝ} {D H C M B ν : ℝ}
    (hH : 0 < H) (hC : 0 ≤ C) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hc : ContinuousOn G (Icc H (2 * H)))
    (hbudget : (∫ t in H..2 * H, G t) ≤ D)
    (hQ : ∀ a ∈ Icc H (2 * H), Q a ≤ C * Real.sqrt (M * Real.sqrt (G a)))
    (hT : ∀ a ∈ Icc H (2 * H), T a ≤ B / (2 * (1+a)^2))
    (hsmall : C * Real.sqrt (M * Real.sqrt (D/H)) + B / (2 * (1+H)^2) < ν/2) :
    ∃ a ∈ Icc H (2 * H), Q a + T a < ν/2 := by
  obtain ⟨a, ha, hG⟩ := dissipation_slice hH hc hbudget
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) hM)) hC
  have h₂ : 2 * (1+H)^2 ≤ 2 * (1+a)^2 := by
    have hh := ha.1
    have hbase : 1 + H ≤ 1 + a := by linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase 2) (by norm_num)
  exact ⟨a, ha, lt_of_le_of_lt (add_le_add ((hQ a ha).trans h₁)
    ((hT a ha).trans (div_le_div_of_nonneg_left hB (by positivity) h₂))) hsmall⟩

theorem deadline_certificate {C M D B ν H : ℝ}
    (hν : 0 < ν) (hH : 0 < H) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (h₁ : C^4 * M^2 * D < (ν/4)^4 * H)
    (h₂ : 2*B < ν*(1+H)^2) :
    C * Real.sqrt (M * Real.sqrt (D/H)) + B / (2 * (1+H)^2) < ν/2 := by
  let z := Real.sqrt (D/H)
  let y := Real.sqrt (M*z)
  have hz : z^2 = D/H := Real.sq_sqrt (by positivity)
  have hy : y^2 = M*z := Real.sq_sqrt (mul_nonneg hM (Real.sqrt_nonneg _))
  have hp : (C*y)^4 = C^4 * M^2 * D / H := calc
    _ = C^4 * (y^2)^2 := by ring
    _ = _ := by rw [hy, mul_pow, hz]; ring
  have hpow : (C*y)^4 < (ν/4)^4 := by
    rw [hp]
    exact (div_lt_iff₀ hH).2 h₁
  have hs : C*y < ν/4 := lt_of_not_ge fun hn =>
    (not_le_of_gt hpow) (pow_le_pow_left₀ (by positivity) hn 4)
  have ht : B/(2*(1+H)^2) < ν/4 :=
    (div_lt_iff₀ (by positivity)).2 (by linarith only [h₂])
  change C*y + _ < _
  linarith only [hs, ht]

#check integrableOn_Ioi_rpow_of_lt
#check integrable_add_left_iff
#check integrable_indicator_iff
#check integral_add_left_eq_self

end FiniteRestart
```
