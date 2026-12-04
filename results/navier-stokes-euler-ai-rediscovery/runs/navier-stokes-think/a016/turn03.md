```lean
open Set MeasureTheory
open scoped Interval

/-- On a smooth time interval, charge critical energy growth only to the
part of `w = |∇|u` left after subtracting multiples of `u` and `ω = curl u`.
The coefficients may vary with time; no Gram determinant needs to be inverted. -/
theorem critical_energy_budget_mod_cancellations
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b ν C : ℝ} (hab : a ≤ b) (hν : 0 < ν)
    (u ω w : ℝ → H) (N : ℝ → H →L[ℝ] ℝ)
    (X dX D F α β : ℝ → ℝ)
    (hd : ∀ t ∈ Icc a b, HasDerivAt X (dX t) t)
    (hD : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hu : ∀ t ∈ Icc a b, N t (u t) = 0)
    (hω : ∀ t ∈ Icc a b, N t (ω t) = 0)
    (hop : ∀ t ∈ Icc a b, ‖N t‖ ≤ C * ‖w t‖ * Real.sqrt (D t))
    (hbal : ∀ t ∈ Icc a b,
      dX t + 2 * ν * D t ≤ 2 * N t (w t) + 2 * F t * ‖w t‖)
    (hiX : IntervalIntegrable dX volume a b)
    (hiD : IntervalIntegrable (fun t => ν * D t) volume a b) :
    let r := fun t => w t - α t • u t - β t • ω t
    let cost := fun t => (C * ‖w t‖ * ‖r t‖) ^ 2 / ν + 2 * F t * ‖w t‖
    IntervalIntegrable cost volume a b →
      X b - X a + (∫ t in a..b, ν * D t) ≤ ∫ t in a..b, cost t := by
  let r (t : ℝ) := w t - α t • u t - β t • ω t
  let s (t : ℝ) := C * ‖w t‖ * ‖r t‖
  let cost (t : ℝ) := (s t) ^ 2 / ν + 2 * F t * ‖w t‖
  change IntervalIntegrable cost volume a b →
    X b - X a + (∫ t in a..b, ν * D t) ≤ ∫ t in a..b, cost t
  intro hi
  have hFTC : (∫ t in a..b, dX t) = X b - X a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hd t (by simpa only [uIcc_of_le hab] using ht)) hiX
  rw [← hFTC, ← intervalIntegral.integral_add hiX hiD]
  apply intervalIntegral.integral_mono_on hab (hiX.add hiD) hi
  intro t ht
  have htransfer : N t (w t) ≤ s t * Real.sqrt (D t) := calc
    N t (w t) = N t (r t) := by simp [r, hu t ht, hω t ht]
    _ ≤ ‖N t (r t)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖N t‖ * ‖r t‖ := (N t).le_opNorm _
    _ ≤ (C * ‖w t‖ * Real.sqrt (D t)) * ‖r t‖ :=
      mul_le_mul_of_nonneg_right (hop t ht) (norm_nonneg _)
    _ = _ := by dsimp only [s]; ring
  have hs : 2 * (s t * Real.sqrt (D t)) * ν ≤ (s t)^2 + ν^2 * D t := calc
    _ ≤ (s t)^2 + ν^2 * (Real.sqrt (D t))^2 := by
      nlinarith only [sq_nonneg (s t - ν * Real.sqrt (D t))]
    _ = _ := by rw [Real.sq_sqrt (hD t ht)]
  have hy : 2 * (s t * Real.sqrt (D t)) ≤ (s t)^2 / ν + ν * D t := calc
    _ ≤ ((s t)^2 + ν^2 * D t) / ν := (le_div_iff₀ hν).2 hs
    _ = _ := by field_simp [hν.ne'] <;> ring
  change dX t + ν * D t ≤ (s t)^2 / ν + 2 * F t * ‖w t‖
  linarith only [hbal t ht, htransfer, hy]
```
