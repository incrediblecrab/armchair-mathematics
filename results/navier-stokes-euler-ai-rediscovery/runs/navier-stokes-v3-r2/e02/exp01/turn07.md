```lean
private theorem scalar_energy_dissipation
    {a b y : ℝ → ℝ} {ν A B U : ℝ}
    (hν : 0 < ν) (hA : 0 ≤ A) (hB : 0 ≤ B) (hU : 0 ≤ U)
    (ha : ContinuousOn a (Icc 0 U))
    (ha₀ : ∀ r ∈ Icc 0 U, 0 ≤ a r)
    (hb₀ : ∀ r ∈ Icc 0 U, 0 ≤ b r)
    (hy₀ : ∀ r ∈ Icc 0 U, 0 ≤ y r)
    (hbi : ∀ t ∈ Icc 0 U, IntervalIntegrable b volume 0 t)
    (habi : ∀ t ∈ Icc 0 U, IntervalIntegrable (fun r => a r * b r) volume 0 t)
    (hbudget : ∀ t ∈ Icc 0 U, (∫ r in (0 : ℝ)..t, b r) ≤ B)
    (hE : ∀ t ∈ Icc 0 U,
      a t ^ 2 + 2 * ν * (∫ r in (0 : ℝ)..t, y r) ≤
        A ^ 2 + 2 * (∫ r in (0 : ℝ)..t, a r * b r)) :
    ∀ t ∈ Icc 0 U, a t ≤ A + 2 * B ∧
      (∫ r in (0 : ℝ)..t, y r) ≤ (A ^ 2 + 2 * (A + 2 * B) * B) / (2 * ν) := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc 0 U).Nonempty from ⟨0, le_rfl, hU⟩) ha
  have sub {t r : ℝ} (ht : t ∈ Icc 0 U) (hr : r ∈ Icc 0 t) : r ∈ Icc 0 U :=
    ⟨hr.1, hr.2.trans ht.2⟩
  have work (t : ℝ) (ht : t ∈ Icc 0 U) :
      (∫ r in (0 : ℝ)..t, a r * b r) ≤ a s * B := by
    calc
      _ ≤ ∫ r in (0 : ℝ)..t, a s * b r :=
        intervalIntegral.integral_mono_on ht.1 (habi t ht) ((hbi t ht).const_mul _)
          (fun r hr => mul_le_mul_of_nonneg_right (hmax (sub ht hr)) (hb₀ r (sub ht hr)))
      _ = a s * (∫ r in (0 : ℝ)..t, b r) := by rw [intervalIntegral.integral_const_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbudget t ht) (ha₀ s hs)
  have hyint : 0 ≤ ∫ r in (0 : ℝ)..s, y r :=
    intervalIntegral.integral_nonneg hs.1 (fun r hr => hy₀ r (sub hs hr))
  have hsbound : a s ≤ A + 2 * B := by
    by_contra! h
    have hpos : 0 < a s := by linarith
    have hAs : A ≤ a s := by linarith
    nlinarith only [hE s hs, work s hs,
      mul_nonneg (show 0 ≤ 2 * ν by positivity) hyint,
      mul_pos (sub_pos.mpr h) hpos, mul_nonneg hA (sub_nonneg.mpr hAs)]
  intro t ht
  refine ⟨(hmax ht).trans hsbound, (le_div_iff₀ (by positivity : 0 < 2 * ν)).mpr ?_⟩
  have hw := (work t ht).trans (mul_le_mul_of_nonneg_right hsbound hB)
  nlinarith only [hE t ht, hw, sq_nonneg (a t)]

private theorem inverse_square_budget {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) :
    (∫ r in (0 : ℝ)..t, B / (1 + r) ^ 2) ≤ B := by
  have hd (r : ℝ) (hr : 0 ≤ r) :
      HasDerivAt (fun z : ℝ => -(B / (1 + z))) (B / (1 + r) ^ 2) r := by
    have hden := (hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_id r)
    have h := ((hasDerivAt_const r B).div hden (by change 1 + r ≠ 0; linarith)).neg
    convert h using 1 <;> simp [id] <;> ring
  have hc : ContinuousOn (fun r : ℝ => B / (1 + r) ^ 2) (Icc 0 t) := by
    apply continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
    intro r hr
    exact pow_ne_zero _ (by change 1 + r ≠ 0; linarith [hr.1])
  have hi : IntervalIntegrable (fun r : ℝ => B / (1 + r) ^ 2) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ht]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hd r (by rw [uIcc_of_le ht] at hr; exact hr.1)) hi]
  have hnon : 0 ≤ B / (1 + t) := by positivity
  simp only [add_zero, div_one]
  linarith
```
