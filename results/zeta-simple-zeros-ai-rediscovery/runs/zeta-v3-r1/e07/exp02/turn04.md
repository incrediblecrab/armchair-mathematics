```lean
open Set MeasureTheory
open scoped ENNReal

namespace PassingCenters

theorem volume_le_of_root_cover {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {G : Set ℝ} {h : ℝ}
    (hcover : ∀ t ∈ G, ∃ i ∈ s, c i ∈ Icc (t-h) (t+h)) :
    volume G ≤ (s.card : ℝ≥0∞) * ENNReal.ofReal (2*h) := by
  classical
  have hlen (u : ℝ) : u+h-(u-h) = 2*h := by ring
  calc
    volume G ≤ volume (⋃ i ∈ s, Icc (c i-h) (c i+h)) := by
      apply measure_mono
      intro t ht
      obtain ⟨i, hi, h₁, h₂⟩ := hcover t ht
      exact mem_iUnion₂.mpr ⟨i, hi, by constructor <;> linarith⟩
    _ ≤ ∑ i ∈ s, volume (Icc (c i-h) (c i+h)) := by exact?
    _ = _ := by simp [Real.volume_Icc, hlen, nsmul_eq_mul]

theorem volume_le_simpleCriticalZeroCount {T h : ℝ} {G : Set ℝ}
    (hN : 0 < zeroCount T)
    (hcert : ∀ t ∈ G, ∃ ρ : ℂ, IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
      0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1 ∧
      ρ.im ∈ Icc (t-h) (t+h)) :
    volume G ≤ (simpleCriticalZeroCount T : ℝ≥0∞) * ENNReal.ofReal (2*h) := by
  classical
  let S : Set ℂ := {ρ : ℂ | IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧
    0 < ρ.im ∧ ρ.im ≤ T ∧ analyticOrderAt riemannZeta ρ = 1}
  change volume G ≤ (S.ncard : ℝ≥0∞) * ENNReal.ofReal (2*h)
  rw [zeroCount, finsum_mem_def] at hN
  have hfin : (Function.support ((nontrivialZerosUpTo T).indicator zetaZeroOrder)).Finite := by
    by_contra hinf
    exact (ne_of_gt hN) (finsum_of_not_hasFiniteSupport hinf)
  have hS : S.Finite := hfin.subset (by
    rintro ρ ⟨hz, _, hpos, hle, hord⟩
    have hm : ρ ∈ nontrivialZerosUpTo T := ⟨hz, hpos, hle⟩
    change (nontrivialZerosUpTo T).indicator zetaZeroOrder ρ ≠ 0
    rw [Set.indicator_of_mem hm]
    simp [zetaZeroOrder, hord])
  have hc : S.ncard = hS.toFinset.card := by exact?
  rw [hc]
  apply volume_le_of_root_cover hS.toFinset Complex.im
  intro t ht
  obtain ⟨ρ, hz, hre, hp, hT, ho, hw⟩ := hcert t ht
  exact ⟨ρ, hS.mem_toFinset.mpr ⟨hz, hre, hp, hT, ho⟩, hw⟩

theorem sine_tests_near_root {h t r : ℝ} (hh : 0 < h)
    (hr : Real.sin (r/(2*h)) = 0) (ht : |t-r| < h/4) :
    2 * |Real.sin (t/(2*h))| ≤ h * |Real.cos (t/(2*h)) / (2*h)| ∧
    4*h*(∫ v in t-h..t+h, (-Real.sin (v/(2*h)) / (2*h)^2)^2) <
      (Real.cos (t/(2*h)) / (2*h))^2 := by
  have h₂ : 0 < 2*h := by positivity
  have hs (x : ℝ) : |Real.sin (x/(2*h))| ≤ |x-r|/(2*h) := by
    rw [show x/(2*h) = (x-r)/(2*h) + r/(2*h) by ring, Real.sin_add, hr,
      mul_zero, add_zero, abs_mul]
    calc
      _ ≤ |Real.sin ((x-r)/(2*h))| * 1 :=
        mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩) (abs_nonneg _)
      _ ≤ _ := by simpa [abs_div, abs_of_pos h₂] using Real.abs_sin_le_abs ((x-r)/(2*h))
  have hst : |Real.sin (t/(2*h))| ≤ 1/8 :=
    (hs t).trans ((div_le_iff₀ h₂).mpr (by linarith only [ht]))
  have hcos : (63/64 : ℝ) ≤ (Real.cos (t/(2*h)))^2 := by
    nlinarith only [mul_self_le_mul_self (abs_nonneg _) hst,
      sq_abs (Real.sin (t/(2*h))), Real.sin_sq_add_cos_sq (t/(2*h))]
  have hca : (1/2 : ℝ) ≤ |Real.cos (t/(2*h))| := by
    by_contra! hn
    nlinarith only [mul_self_le_mul_self (abs_nonneg _) hn.le,
      sq_abs (Real.cos (t/(2*h))), hcos]
  constructor
  · calc
      _ ≤ 1/4 := by linarith only [hst]
      _ ≤ |Real.cos (t/(2*h))|/2 := by linarith only [hca]
      _ = _ := by rw [abs_div, abs_of_pos h₂]; field_simp [hh.ne'] <;> ring
  · have hI : (∫ v in t-h..t+h, (-Real.sin (v/(2*h)) / (2*h)^2)^2) ≤
          (2*h)*((5/8 : ℝ)/(2*h)^2)^2 := by
      calc
        _ ≤ ∫ _v in t-h..t+h, ((5/8 : ℝ)/(2*h)^2)^2 := by
          apply intervalIntegral.integral_mono_on (by linarith)
          · exact (show Continuous (fun v : ℝ => (-Real.sin (v/(2*h))/(2*h)^2)^2)
              by fun_prop).intervalIntegrable _ _
          · exact intervalIntegrable_const
          intro v hv
          have hsv : |Real.sin (v/(2*h))| ≤ 5/8 := by
            apply (hs v).trans
            apply (div_le_iff₀ h₂).mpr
            exact abs_le.mpr ⟨by linarith [hv.1, (abs_lt.mp ht).1],
              by linarith [hv.2, (abs_lt.mp ht).2]⟩
          have hr₁ : |-Real.sin (v/(2*h)) / (2*h)^2| ≤ (5/8)/(2*h)^2 := by
            rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg _)]
            exact div_le_div_of_nonneg_right hsv (sq_nonneg _)
          nlinarith only [mul_self_le_mul_self (abs_nonneg _) hr₁,
            sq_abs (-Real.sin (v/(2*h)) / (2*h)^2)]
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    calc
      _ ≤ 4*h*((2*h)*((5/8 : ℝ)/(2*h)^2)^2) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
      _ = (25/32 : ℝ)/(2*h)^2 := by field_simp [hh.ne'] <;> ring
      _ < (Real.cos (t/(2*h)))^2/(2*h)^2 :=
        div_lt_div_of_pos_right (by linarith only [hcos]) (by positivity)
      _ = _ := by rw [div_pow]

end PassingCenters
```
