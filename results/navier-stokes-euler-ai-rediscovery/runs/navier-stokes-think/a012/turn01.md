```lean
open Set MeasureTheory
open scoped Interval

/-- For shifted enstrophy `Y`, suppose the logarithmic growth rate is bounded
by `low + angular`, with bounded cumulative `low` cost. A cubic growth bound
then forces at least logarithmic cumulative angular cost at finite breakdown;
mere divergence of that cost is not enough. -/
theorem logarithmic_angular_cost_of_breakdown
    {a T C budget : ℝ} {Y low angular : ℝ → ℝ}
    (hC : 0 < C)
    (hY : ∀ t ∈ Ico a T, 0 < Y t)
    (hd : ∀ t ∈ Ico a T, DifferentiableAt ℝ Y t)
    (hcubic : ∀ t ∈ Ico a T, deriv Y t ≤ C * Y t ^ 3)
    (hgrowth : ∀ t ∈ Ico a T, deriv Y t / Y t ≤ low t + angular t)
    (hiLog : ∀ t ∈ Ico a T,
      IntervalIntegrable (fun s => deriv Y s / Y s) volume a t)
    (hiLow : ∀ t ∈ Ico a T, IntervalIntegrable low volume a t)
    (hiAng : ∀ t ∈ Ico a T, IntervalIntegrable angular volume a t)
    (hbudget : ∀ t ∈ Ico a T, (∫ s in a..t, low s) ≤ budget)
    (hbreak : ∀ t ∈ Ico a T, ∀ M : ℝ, ∃ s ∈ Ico t T, M ≤ Y s) :
    ∀ t ∈ Ico a T, -Real.log (2 * C * (T - t)) / 2 - Real.log (Y a) - budget
      ≤ ∫ s in a..t, angular s := by
  let F : ℝ → ℝ := fun x => 1 / Y x ^ 2 + 2 * C * x
  have hF (x : ℝ) (hx : x ∈ Ico a T) :
      HasDerivAt F (2 * C - 2 * deriv Y x / Y x ^ 3) x := by
    have hp := (hasDerivAt_const x (1 : ℝ)).div
      ((hd x hx).hasDerivAt.pow 2) (pow_ne_zero 2 (hY x hx).ne')
    have hl := (hasDerivAt_const x (2 * C)).mul (hasDerivAt_id x)
    have hh := hp.add hl
    change HasDerivAt F _ x at hh
    convert hh using 1 <;> first
      | rfl
      | (simp [Pi.pow_apply] <;> field_simp [(hY x hx).ne'] <;> ring)
  have hmono : MonotoneOn F (Ico a T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico a T)
    · exact fun x hx => (hF x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hF x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Ico a T := interior_subset hx
      rw [(hF x hx').deriv, sub_nonneg]
      apply (div_le_iff₀ (pow_pos (hY x hx') 3)).2
      linarith only [hcubic x hx']
  intro t ht
  have hrate : 1 / Y t ^ 2 ≤ 2 * C * (T - t) := by
    by_contra! hbad
    let d : ℝ := 1 / Y t ^ 2 - 2 * C * (T - t)
    have hdpos : 0 < d := sub_pos.mpr hbad
    obtain ⟨s, hs, hbig⟩ := hbreak t ht (1 + 1 / d)
    have hs' : s ∈ Ico a T := ⟨ht.1.trans hs.1, hs.2⟩
    have hone : 1 ≤ Y s := by linarith only [hbig, one_div_pos.mpr hdpos]
    have hrec : 1 / d < Y s := by linarith only [hbig]
    have hsmall : 1 / Y s ^ 2 < d := by
      apply (div_lt_iff₀ (pow_pos (hY s hs') 2)).2
      calc
        1 < Y s * d := (div_lt_iff₀ hdpos).1 hrec
        _ ≤ (Y s * d) * Y s := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left hone (mul_nonneg (hY s hs').le hdpos.le)
        _ = d * Y s ^ 2 := by ring
    have hm := hmono ht hs' hs.1
    change 1 / Y t ^ 2 + 2 * C * t ≤ 1 / Y s ^ 2 + 2 * C * s at hm
    dsimp only [d] at hsmall
    have htime := mul_le_mul_of_nonneg_left hs.2.le (show 0 ≤ 2 * C by positivity)
    linarith only [hm, hsmall, htime]
  have hincl {s : ℝ} (hs : s ∈ Icc a t) : s ∈ Ico a T :=
    ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hFTC : (∫ s in a..t, deriv Y s / Y s) = Real.log (Y t) - Real.log (Y a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hiLog t ht)
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    exact (hd s (hincl hs)).hasDerivAt.log (hY s (hincl hs)).ne'
  have hcost : Real.log (Y t) - Real.log (Y a) ≤ budget + ∫ s in a..t, angular s := calc
    _ = ∫ s in a..t, deriv Y s / Y s := hFTC.symm
    _ ≤ ∫ s in a..t, low s + angular s :=
      intervalIntegral.integral_mono_on ht.1 (hiLog t ht) ((hiLow t ht).add (hiAng t ht))
        (fun s hs => hgrowth s (hincl hs))
    _ = (∫ s in a..t, low s) + ∫ s in a..t, angular s :=
      intervalIntegral.integral_add (hiLow t ht) (hiAng t ht)
    _ ≤ _ := add_le_add_right (hbudget t ht) _
  have hlog := Real.log_le_log (one_div_pos.mpr (pow_pos (hY t ht) 2)) hrate
  rw [one_div, Real.log_inv, Real.log_pow] at hlog
  linarith only [hlog, hcost]
```
