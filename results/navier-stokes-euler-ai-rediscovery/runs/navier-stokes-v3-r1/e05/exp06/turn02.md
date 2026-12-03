```lean
open Set Filter

theorem narrow_width_compare {E : ℝ → ℝ} {a b R : ℝ}
    (hd : ∀ t ≥ R, DifferentiableAt ℝ E t)
    (hs : ∀ t > R, deriv E t ≤ -a * (E t - b)) :
    ∀ t ≥ R, E t ≤ b + ((E R - b) * Real.exp (a * R)) * Real.exp (-(a * t)) := by
  let F : ℝ → ℝ := fun t => (E t - b) * Real.exp (a * t)
  have hF (t : ℝ) (ht : R ≤ t) :
      HasDerivAt F ((deriv E t + a * (E t - b)) * Real.exp (a*t)) t := by
    have hex : HasDerivAt (fun z : ℝ => Real.exp (a*z)) (Real.exp (a*t)*a) t := by
      simpa using (((hasDerivAt_id t).const_mul a).exp)
    have h := (((hd t ht).hasDerivAt.sub_const b).mul hex)
    convert h using 1 <;> first | rfl | ring
  have ha : AntitoneOn F (Ici R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht => (hF t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hF t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hF t (le_of_lt ht)).deriv]
      apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
      linarith only [hs t ht]
  intro t ht
  have h := ha (mem_Ici.mpr (le_refl R)) (mem_Ici.mpr ht) ht
  change (E t - b) * Real.exp (a*t) ≤ (E R - b) * Real.exp (a*R) at h
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(a*t))).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h'
  linarith only [h']

theorem narrow_width_no_negative_tail {E : ℝ → ℝ} {R δ : ℝ} (hδ : 0 < δ)
    (hn : ∀ t ≥ R, 0 ≤ E t)
    (hd : ∀ t ≥ R, DifferentiableAt ℝ E t)
    (hs : ∀ t > R, deriv E t ≤ -δ) : False := by
  let F : ℝ → ℝ := fun t => E t + δ * t
  have hF (t : ℝ) (ht : R ≤ t) : HasDerivAt F (deriv E t + δ) t := by
    simpa [F] using (hd t ht).hasDerivAt.add ((hasDerivAt_id t).const_mul δ)
  have ha : AntitoneOn F (Ici R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t ht => (hF t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hF t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hF t (le_of_lt ht)).deriv]
      linarith only [hs t ht]
  let t := R + (E R + 1) / δ
  have ht : R ≤ t := by
    dsimp [t]
    have := hn R le_rfl
    linarith [div_nonneg (show 0 ≤ E R + 1 by linarith) hδ.le]
  have h := ha (mem_Ici.mpr (le_refl R)) (mem_Ici.mpr ht) ht
  change E t + δ*t ≤ E R + δ*R at h
  have heq : δ*t = δ*R + E R + 1 := by
    dsimp [t]
    field_simp [hδ.ne']
    <;> ring
  linarith only [h, heq, hn t ht]

#check Real.tendsto_exp_atBot
#check Filter.Tendsto.const_mul_atTop
#check Filter.tendsto_neg_atTop_atBot
#check tendsto_order
#check eLpNorm_mono_ae
```
