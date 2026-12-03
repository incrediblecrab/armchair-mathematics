```lean
open Set MeasureTheory

/-- A scalar Fourier-mild blowup obstruction. In `hmild`, the substitution
`q = √(r - s)` removes the heat kernel's time singularity. Unboundedness forces
the stated rate at every earlier time, without a continuation hypothesis. -/
theorem fourier_mild_blowup_rate
    {W : ℝ → ℝ} {T F c : ℝ} (hF : 0 ≤ F) (hc : 0 < c)
    (hW : ContinuousOn W (Ico 0 T))
    (hn : ∀ s ∈ Ico 0 T, 0 ≤ W s)
    (hmild : ∀ t r : ℝ, 0 ≤ t → t ≤ r → r < T →
      W r ≤ W t + (r - t) * F +
        c * (∫ q in (0 : ℝ)..Real.sqrt (r - t), W (r - q ^ 2) ^ 2))
    (hunbounded : ∀ t ∈ Ico 0 T, ∀ M : ℝ, ∃ r ∈ Ico t T, M ≤ W r) :
    ∀ t ∈ Ico 0 T, 1 ≤ 4 * c * Real.sqrt (T - t) * (W t + (T - t) * F) := by
  intro t ht
  by_contra! hsmall
  let B := c * Real.sqrt (T - t)
  have hB : 0 < B := mul_pos hc (Real.sqrt_pos.2 (sub_pos.2 ht.2))
  let L := 1 / (2 * B)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hlin : W t + (T - t) * F < L / 2 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    change (W t + (T - t) * F) * 2 < 1 / (2 * B)
    apply (lt_div_iff₀ (by positivity : 0 < 2 * B)).2
    calc
      _ = 4 * c * Real.sqrt (T - t) * (W t + (T - t) * F) := by
        dsimp only [B]
        ring
      _ < 1 := hsmall
  have hstart : W t ≤ L := by
    linarith only [hlin, hL, mul_nonneg (sub_nonneg.2 ht.2.le) hF]
  obtain ⟨r, hr, hbig⟩ := hunbounded t ht L
  have htr : ContinuousOn W (Icc t r) :=
    hW.mono fun y hy => ⟨ht.1.trans hy.1, lt_of_le_of_lt hy.2 hr.2⟩

  -- Take the first crossing: the mild integral only sees times up to that crossing.
  let S : Set (Icc t r) := {y | W (y : ℝ) = L}
  have hclosed : IsClosed S := by
    have h : Continuous (fun y : Icc t r => W (y : ℝ)) :=
      continuousOn_iff_continuous_restrict.mp htr
    exact isClosed_eq h continuous_const
  have hne : S.Nonempty := by
    obtain ⟨y, hy, heq⟩ := intermediate_value_Icc hr.1 htr
      (show L ∈ Icc (W t) (W r) from ⟨hstart, hbig⟩)
    exact ⟨⟨y, hy⟩, heq⟩
  obtain ⟨z, hz, hzmin⟩ := hclosed.isCompact.exists_isLeast hne
  have hzval : W (z : ℝ) = L := hz
  have hcap (y : ℝ) (hy : y ∈ Icc t (z : ℝ)) : W y ≤ L := by
    by_contra! h
    have hty : ContinuousOn W (Icc t y) :=
      htr.mono fun a ha => ⟨ha.1, ha.2.trans (hy.2.trans z.2.2)⟩
    obtain ⟨u, hu, huv⟩ := intermediate_value_Icc hy.1 hty
      (show L ∈ Icc (W t) (W y) from ⟨hstart, h.le⟩)
    have huJ : u ∈ Icc t r := ⟨hu.1, hu.2.trans (hy.2.trans z.2.2)⟩
    have hzu : (z : ℝ) ≤ u := hzmin (show (⟨u, huJ⟩ : Icc t r) ∈ S from huv)
    have heqy : y = (z : ℝ) := le_antisymm hy.2 (hzu.trans hu.2)
    exact (lt_irrefl L) (by simpa only [heqy, hzval] using h)

  let d := Real.sqrt ((z : ℝ) - t)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = (z : ℝ) - t := Real.sq_sqrt (sub_nonneg.2 z.2.1)
  have htime (q : ℝ) (hq : q ∈ Icc 0 d) : (z : ℝ) - q ^ 2 ∈ Icc t (z : ℝ) := by
    have hp := pow_le_pow_left₀ hq.1 hq.2 2
    constructor <;> linarith only [hp, hd2, sq_nonneg q]
  have hcomp : ContinuousOn (fun q : ℝ => W ((z : ℝ) - q ^ 2)) (Icc 0 d) := by
    have hp : ContinuousOn (fun q : ℝ => (z : ℝ) - q ^ 2) (Icc 0 d) := by fun_prop
    exact htr.comp hp fun q hq => ⟨(htime q hq).1, (htime q hq).2.trans z.2.2⟩
  have hint : IntervalIntegrable (fun q : ℝ => W ((z : ℝ) - q ^ 2) ^ 2) volume 0 d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hd]
    exact hcomp.pow 2
  have hi : (∫ q in (0 : ℝ)..d, W ((z : ℝ) - q ^ 2) ^ 2) ≤ d * L ^ 2 := by
    calc
      _ ≤ ∫ _q in (0 : ℝ)..d, L ^ 2 := by
        apply intervalIntegral.integral_mono_on hd hint intervalIntegrable_const
        intro q hq
        have hqt := htime q hq
        exact pow_le_pow_left₀
          (hn _ ⟨ht.1.trans hqt.1, lt_of_le_of_lt (hqt.2.trans z.2.2) hr.2⟩)
          (hcap _ hqt) 2
      _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]

  have hdiff : (z : ℝ) - t ≤ T - t := sub_le_sub_right (z.2.2.trans hr.2.le) t
  have hdT : d ≤ Real.sqrt (T - t) := Real.sqrt_le_sqrt hdiff
  have hcost : c * (∫ q in (0 : ℝ)..d, W ((z : ℝ) - q ^ 2) ^ 2) ≤ B * L ^ 2 := by
    calc
      _ ≤ c * (d * L ^ 2) := mul_le_mul_of_nonneg_left hi hc.le
      _ ≤ c * (Real.sqrt (T - t) * L ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdT (sq_nonneg L)) hc.le
      _ = _ := by dsimp only [B]; ring
  have hBL : B * L = 1 / 2 := by
    dsimp only [L]
    field_simp [hB.ne'] <;> ring
  have hquad : B * L ^ 2 = L / 2 := calc
    _ = (B * L) * L := by ring
    _ = _ := by rw [hBL]; ring
  have he := hmild t (z : ℝ) ht.1 z.2.1 (lt_of_le_of_lt z.2.2 hr.2)
  change W (z : ℝ) ≤ W t + ((z : ℝ) - t) * F +
    c * (∫ q in (0 : ℝ)..d, W ((z : ℝ) - q ^ 2) ^ 2) at he
  rw [hzval] at he
  linarith only [he, hlin, hcost, hquad, mul_le_mul_of_nonneg_right hdiff hF]
```
