```lean
theorem sweep_slice_mass_integral (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hs : A+B=2) :
    (∫ t : ℝ in 0..1, min (t/A) ((1-t)/B)) = 1/4 := by
  let f := fun t : ℝ => min (t/A) ((1-t)/B)
  have hc : Continuous f := by dsimp only [f]; fun_prop
  have h₀ : 0 ≤ A/2 := by positivity
  have h₁ : A/2 ≤ 1 := by linarith
  have cross (t : ℝ) : t/A ≤ (1-t)/B ↔ t ≤ A/2 := by
    rw [div_le_div_iff₀ hA hB]
    have H : t*(A+B) = t*2 := congrArg (fun z : ℝ => t*z) hs
    constructor <;> intro h <;> linarith only [H,h]
  change (∫ t : ℝ in 0..1, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (A/2)) (hc.intervalIntegrable (A/2) 1)]
  have left : (∫ t : ℝ in 0..A/2, f t) = ∫ t : ℝ in 0..A/2, t/A := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h₀] at ht
    exact min_eq_left ((cross t).mpr ht.2)
  have right : (∫ t : ℝ in A/2..1, f t) = ∫ t : ℝ in A/2..1, (1-t)/B := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h₁] at ht
    apply min_eq_right
    rw [div_le_div_iff₀ hB hA]
    have H : t*(A+B) = t*2 := congrArg (fun z : ℝ => t*z) hs
    linarith only [ht.1,H]
  rw [left,right,intervalIntegral.integral_div,intervalIntegral.integral_div]
  have hsub (a b : ℝ) : (∫ x : ℝ in a..b, 1-x) =
      (∫ _ : ℝ in a..b, (1:ℝ)) - ∫ x : ℝ in a..b, x :=
    intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun x : ℝ => x)
      (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)
  rw [hsub,intervalIntegral.integral_const,integral_id,integral_id]
  simp only [smul_eq_mul,mul_one]
  rw [show B=2-A by linarith only [hs]]
  have hn : 2-A ≠ 0 := by linarith only [hs,hB]
  field_simp [hA.ne',hn] <;> ring

theorem sweep_clip_eliminate (A B d e : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hs : A+B=2) :
    let lo := (|d|-1/2)/B
    let hi := (1/2-|e|)/A
    let r := max lo (min 0 hi)
    ((∃ s : ℝ, |d| ≤ 1/2+B*s ∧ |e| ≤ 1/2-A*s) ↔ A*|d|+B*|e| ≤ 1) ∧
    (A*|d|+B*|e| ≤ 1 → |d| ≤ 1/2+B*r ∧ |e| ≤ 1/2-A*r ∧
      ∀ s : ℝ, |d| ≤ 1/2+B*s → |e| ≤ 1/2-A*s → r^2 ≤ s^2) := by
  intro lo hi r
  have box (s : ℝ) :
      (|d| ≤ 1/2+B*s ∧ |e| ≤ 1/2-A*s) ↔ lo ≤ s ∧ s ≤ hi := by
    dsimp only [lo,hi]
    rw [div_le_iff₀ hB,le_div_iff₀ hA]
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith only [hl,hr]
  have diamond : lo ≤ hi ↔ A*|d|+B*|e| ≤ 1 := by
    dsimp only [lo,hi]
    rw [div_le_div_iff₀ hB hA]
    constructor <;> intro H <;> linarith only [H,hs]
  constructor
  · constructor
    · rintro ⟨s,h⟩
      obtain ⟨hl,hr⟩ := (box s).mp h
      exact diamond.mp (hl.trans hr)
    · intro h
      exact ⟨lo,(box lo).mpr ⟨le_rfl,diamond.mpr h⟩⟩
  · intro h
    have h₀ : lo ≤ hi := diamond.mpr h
    have hr : lo ≤ r ∧ r ≤ hi :=
      ⟨le_max_left _ _,max_le h₀ (min_le_right _ _)⟩
    refine ⟨((box r).mpr hr).1,((box r).mpr hr).2,?_⟩
    intro s hl hh
    obtain ⟨hls,hsh⟩ := (box s).mp ⟨hl,hh⟩
    by_cases hneg : hi ≤ 0
    · have heq : r=hi := by simp [r,min_eq_right hneg,max_eq_right h₀]
      rw [heq]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hsh)
        (show 0 ≤ -s-hi by linarith only [hsh,hneg])]
    · have hpos := le_of_lt (lt_of_not_ge hneg)
      by_cases hleft : lo ≤ 0
      · have heq : r=0 := by simp [r,min_eq_left hpos,max_eq_right hleft]
        rw [heq]
        simpa using sq_nonneg s
      · have hlpos := le_of_lt (lt_of_not_ge hleft)
        have heq : r=lo := by simp [r,min_eq_left hpos,max_eq_left hlpos]
        rw [heq]
        exact pow_le_pow_left₀ hlpos hls 2

#check MeasureTheory.integral_image_eq_integral_abs_deriv_smul
#check MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
#check MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
#check Real.arcsin_lt_pi_div_two
#check Real.neg_pi_div_two_lt_arcsin
#check Real.strictMonoOn_arcsin
#check Real.sin_lt_sin_of_lt_of_le_pi_div_two
#check Real.arcsin_sin
#check MeasureTheory.integral_indicator
#check MeasureTheory.integral_const
#check Real.volume_Ioo
```
