```lean
open scoped ENNReal

def oppositeSlot (x : ℝ) : Set ℝ :=
  {s | x ≤ 2 * |s| ∧ 2 * |s| ≤ 1 + x}

def oppositeSlotRegion : Set (ℝ × ℝ × ℝ) :=
  {p | p.2.1 ∈ oppositeSlot p.1 ∧ p.2.2 ∈ oppositeSlot (-p.1)}

theorem oppositeSlot_meas_pre {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {p | b p ∈ oppositeSlot (a p)} := by
  exact (measurableSet_le ha (measurable_const.mul hb.abs)).inter
    (measurableSet_le (measurable_const.mul hb.abs) (measurable_const.add ha))

theorem oppositeSlotRegion_meas : MeasurableSet oppositeSlotRegion := by
  change MeasurableSet
    ({p : ℝ × ℝ × ℝ | p.2.1 ∈ oppositeSlot p.1} ∩
     {p : ℝ × ℝ × ℝ | p.2.2 ∈ oppositeSlot (-p.1)})
  exact (oppositeSlot_meas_pre (by fun_prop) (by fun_prop)).inter
    (oppositeSlot_meas_pre (by fun_prop) (by fun_prop))

theorem oppositeSlot_volume (x : ℝ) :
    volume (oppositeSlot x) = ENNReal.ofReal (1 + min x 0) := by
  by_cases hx : x ≤ 0
  · have H : oppositeSlot x = Icc (-(1+x)/2) ((1+x)/2) := by
      ext s
      simp only [oppositeSlot, mem_setOf_eq, mem_Icc]
      rcases le_total 0 s with hs | hs
      · rw [abs_of_nonneg hs]
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      · rw [abs_of_nonpos hs]
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rw [H, Real.volume_Icc, min_eq_left hx]
    congr 1 <;> ring
  · have hp : 0 < x := lt_of_not_ge hx
    have H : oppositeSlot x =
        Icc (-(1+x)/2) (-x/2) ∪ Icc (x/2) ((1+x)/2) := by
      ext s
      simp only [oppositeSlot, mem_setOf_eq, mem_union, mem_Icc]
      rcases le_total 0 s with hs | hs
      · rw [abs_of_nonneg hs]
        constructor
        · rintro ⟨h₁,h₂⟩
          right
          constructor <;> linarith
        · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) <;> constructor <;> linarith
      · rw [abs_of_nonpos hs]
        constructor
        · rintro ⟨h₁,h₂⟩
          left
          constructor <;> linarith
        · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) <;> constructor <;> linarith
    have hd : Disjoint (Icc (-(1+x)/2) (-x/2)) (Icc (x/2) ((1+x)/2)) := by
      apply Set.disjoint_left.mpr
      intro s hs ht
      linarith [hs.2, ht.1]
    rw [H, measure_union hd measurableSet_Icc, Real.volume_Icc, Real.volume_Icc,
      min_eq_right hp.le, show -x/2 - (-(1+x)/2) = 1/2 by ring,
      show (1+x)/2 - x/2 = 1/2 by ring,
      ← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    norm_num

private theorem oppositeSlot_tent_integral :
    (∫⁻ x : ℝ, ENNReal.ofReal (1 - |x|)) = 1 := by
  have hc : Continuous (fun x : ℝ => 1 - |x|) := by fun_prop
  have hi := hc.intervalIntegrable (μ := volume) (-1) 1
  have ha : ∀ᵐ x ∂(volume.restrict (Ioc (-1:ℝ) 1)), 0 ≤ 1 - |x| := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (s := Ioc (-1:ℝ) 1) measurableSet_Ioc] with x hx
    exact sub_nonneg.mpr (abs_le.mpr ⟨hx.1.le, hx.2⟩)
  have hL : (∫ x : ℝ in (-1)..0, 1 - |x|) =
      ∫ x : ℝ in (-1)..0, 1 + x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hx
    rw [abs_of_nonpos hx.2]
    ring
  have hR : (∫ x : ℝ in 0..1, 1 - |x|) =
      ∫ x : ℝ in 0..1, 1 - x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    rw [abs_of_nonneg hx.1]
  have hval : (∫ x : ℝ in (-1)..1, 1 - |x|) = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-1) 0)
      (hc.intervalIntegrable (μ := volume) 0 1), hL, hR]
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _)]
    norm_num [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  calc
    _ = ∫⁻ x in Ioc (-1:ℝ) 1, ENNReal.ofReal (1 - |x|) := by
      rw [← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ Ioc (-1:ℝ) 1
      · simp [hx]
      · rw [indicator_of_notMem hx, ENNReal.ofReal_of_nonpos]
        by_cases hl : -1 < x
        · have hh : 1 < x := lt_of_not_ge (fun h => hx ⟨hl,h⟩)
          linarith [le_abs_self x]
        · linarith [neg_abs_le x, le_of_not_gt hl]
    _ = ENNReal.ofReal (∫ x : ℝ in (-1)..1, 1 - |x|) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
      exact (ofReal_integral_eq_lintegral_ofReal hi.1 ha).symm
    _ = 1 := by rw [hval, ENNReal.ofReal_one]

private theorem oppositeSlot_secant {x y s t : ℝ}
    (hs : s ∈ oppositeSlot x) (ht : t ∈ oppositeSlot y) :
    |x-y| ≤ 1 + 2*|s-t| := by
  have h₁ : |s| ≤ |s-t| + |t| := by simpa using abs_add_le (s-t) t
  have h₂ : |t| ≤ |s-t| + |s| := by
    simpa [abs_sub_comm t s] using abs_add_le (t-s) s
  apply abs_le.mpr
  constructor <;> linarith only [hs.1, hs.2, ht.1, ht.2, h₁, h₂]

/-- A common unit-mass witness for both opposite-edge rails and both pairs
of tilts. In the scaled tetrahedron coordinates `(x,s,w)`, a tilted line
of slope `(k,l)` has `x`-span at most `1/(1-2*min |k| |l|)` whenever the
denominator is positive. In particular either slope coordinate can vanish;
the same witness works for both choices. -/
theorem oppositeSlot_joint_certificate :
    ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod volume))
        oppositeSlotRegion = 1 ∧
    (∀ p ∈ oppositeSlotRegion, |p.2.1| ≤ (1+p.1)/2 ∧ |p.2.2| ≤ (1-p.1)/2) ∧
    (∀ x : ℝ, volume (oppositeSlot x) ≤ 1) ∧
    (∀ k l a b x y : ℝ,
      (x, a+k*x, b+l*x) ∈ oppositeSlotRegion →
      (y, a+k*y, b+l*y) ∈ oppositeSlotRegion →
      (1-2*min |k| |l|)*|x-y| ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Measure.prod_apply oppositeSlotRegion_meas]
    change (∫⁻ x : ℝ, ((volume : Measure ℝ).prod volume)
      (oppositeSlot x ×ˢ oppositeSlot (-x))) = 1
    rw [← oppositeSlot_tent_integral]
    apply lintegral_congr
    intro x
    rw [Measure.prod_prod, oppositeSlot_volume, oppositeSlot_volume]
    rcases le_total 0 x with hx | hx
    · simp [min_eq_right hx, min_eq_left (neg_nonpos.mpr hx), abs_of_nonneg hx,
        sub_eq_add_neg]
    · simp [min_eq_left hx, min_eq_right (neg_nonneg.mpr hx), abs_of_nonpos hx]
  · intro p hp
    obtain ⟨hs,hw⟩ := hp
    constructor <;> linarith only [hs.2, hw.2]
  · intro x
    rw [oppositeSlot_volume, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [min_le_right x (0:ℝ)])
  · intro k l a b x y hx hy
    have hs := oppositeSlot_secant hx.1 hy.1
    have hw := oppositeSlot_secant hx.2 hy.2
    change |x-y| ≤ 1 + 2*|(a+k*x)-(a+k*y)| at hs
    change |-x- -y| ≤ 1 + 2*|(b+l*x)-(b+l*y)| at hw
    rw [show (a+k*x)-(a+k*y) = k*(x-y) by ring, abs_mul] at hs
    rw [show -x- -y = -(x-y) by ring, abs_neg,
      show (b+l*x)-(b+l*y) = l*(x-y) by ring, abs_mul] at hw
    rcases le_total |k| |l| with h | h
    · rw [min_eq_left h]
      linarith only [hs]
    · rw [min_eq_right h]
      linarith only [hw]
```
