```lean
open Set MeasureTheory

/-- For the energy cutoff `χ^8`, the pressure commutator involves `χ^7`.
Taking `a = χ x`, `b = χ y`, and `r = dist x y`, its singular part is
dominated by a single radial kernel, independent of `y`, with unit radial
mass in dimension three. The weight left at `y` is exactly `χ y ^ 6`. -/
theorem septic_pressure_commutator_majorant (R : ℝ) (hR : 0 < R) :
    ∃ H : ℝ → ℝ, Measurable H ∧ (∀ r, 0 ≤ H r) ∧
      Integrable (fun r : ℝ => r ^ 2 * H r) ∧
      (∫ r : ℝ, r ^ 2 * H r) = 1 ∧
      ∀ r a b k κ : ℝ, 0 ≤ r → a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
        |a - b| ≤ r / R → |k| * r ^ 3 ≤ κ →
        |a ^ 7 - b ^ 7| * |k| ≤ κ * (448 * b ^ 6 * H r + 8 / R ^ 3) := by
  let H : ℝ → ℝ := (Ioc (0 : ℝ) R).indicator (fun r => R⁻¹ * (r ^ 2)⁻¹)
  have hHm : Measurable H := by
    apply Measurable.indicator _ measurableSet_Ioc
    fun_prop
  have hH (r : ℝ) : 0 ≤ H r := by
    by_cases hr : r ∈ Ioc (0 : ℝ) R
    · simp only [H, indicator_of_mem hr]
      positivity
    · simp [H, hr]
  have hid : (fun r : ℝ => r ^ 2 * H r) =
      (Ioc (0 : ℝ) R).indicator (fun _ : ℝ => R⁻¹) := by
    funext r
    by_cases hr : r ∈ Ioc (0 : ℝ) R
    · simp only [H, indicator_of_mem hr]
      have hn : r ≠ 0 := ne_of_gt hr.1
      field_simp [hn, hR.ne'] <;> ring
    · simp [H, hr]
  refine ⟨H, hHm, hH, ?_, ?_, ?_⟩
  · rw [hid, integrable_indicator_iff measurableSet_Ioc]
    have hc : IntervalIntegrable (fun _ : ℝ => R⁻¹) volume 0 R := intervalIntegrable_const
    exact hc.1
  · rw [hid, integral_indicator measurableSet_Ioc]
    simp [Measure.real_def, Real.volume_Ioc, hR.le, hR.ne', smul_eq_mul]
  · intro r a b k κ hr ha hb hlip hk
    obtain ⟨ha₀, ha₁⟩ := ha
    obtain ⟨hb₀, hb₁⟩ := hb
    have hd : 0 ≤ r / R := div_nonneg hr hR.le
    have hcoef : 0 ≤ 448 * b ^ 6 * H r + 8 / R ^ 3 :=
      add_nonneg (mul_nonneg (by positivity) (hH r)) (by positivity)
    have hdiff : |a ^ 7 - b ^ 7| ≤ r ^ 3 * (448 * b ^ 6 * H r + 8 / R ^ 3) := by
      by_cases hz : r = 0
      · have hz' : |a - b| ≤ 0 := by simpa only [hz, zero_div] using hlip
        have hab : a = b := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz' (abs_nonneg _)))
        simp [hz, hab]
      have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
      by_cases hdb : r / R ≤ b
      · have hin : r ∈ Ioc (0 : ℝ) R := ⟨hr', by
          simpa only [one_mul] using (div_le_iff₀ hR).mp (hdb.trans hb₁)⟩
        have ham : a ≤ 2 * b := by linarith [(abs_le.mp hlip).2]
        have hbm : b ≤ 2 * b := by linarith
        let S : ℝ → ℝ → ℝ := fun u v =>
          u ^ 6 + u ^ 5 * v + u ^ 4 * v ^ 2 + u ^ 3 * v ^ 3 +
            u ^ 2 * v ^ 4 + u * v ^ 5 + v ^ 6
        have hS₀ : 0 ≤ S a b := by dsimp [S]; positivity
        have hSm : S a b ≤ S (2 * b) (2 * b) := by
          dsimp only [S]
          gcongr
        have heq : a ^ 7 - b ^ 7 = (a - b) * S a b := by dsimp [S]; ring
        calc
          |a ^ 7 - b ^ 7| = |a - b| * S a b := by
            rw [heq, abs_mul, abs_of_nonneg hS₀]
          _ ≤ (r / R) * S (2 * b) (2 * b) := mul_le_mul hlip hSm hS₀ hd
          _ = r ^ 3 * (448 * b ^ 6 * H r) := by
            simp only [S, H, indicator_of_mem hin]
            field_simp [hz, hR.ne'] <;> ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
            (pow_nonneg hr 3)
      · have hbd : b ≤ r / R := le_of_lt (lt_of_not_ge hdb)
        have had : a ≤ 2 * (r / R) := by linarith [(abs_le.mp hlip).2]
        have cap (z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) (hzd : z ≤ 2 * (r / R)) :
            z ^ 7 ≤ 8 * (r / R) ^ 3 := calc
          z ^ 7 = z ^ 3 * z ^ 4 := by ring
          _ ≤ (2 * (r / R)) ^ 3 * (1 : ℝ) ^ 4 := by gcongr
          _ = _ := by ring
        have ha' := cap a ha₀ ha₁ had
        have hb' := cap b hb₀ hb₁ (by linarith)
        calc
          |a ^ 7 - b ^ 7| ≤ 8 * (r / R) ^ 3 := abs_le.mpr
            ⟨by linarith [pow_nonneg ha₀ 7], by linarith [pow_nonneg hb₀ 7]⟩
          _ = r ^ 3 * (8 / R ^ 3) := by rw [div_pow]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (mul_nonneg (by positivity) (hH r))) (pow_nonneg hr 3)
    calc
      |a ^ 7 - b ^ 7| * |k| ≤
          (r ^ 3 * (448 * b ^ 6 * H r + 8 / R ^ 3)) * |k| :=
        mul_le_mul_of_nonneg_right hdiff (abs_nonneg k)
      _ = (|k| * r ^ 3) * (448 * b ^ 6 * H r + 8 / R ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hk hcoef
```
