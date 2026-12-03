```lean
open Set Filter
open scoped Topology

private theorem rms_compare {E : ℝ → ℝ} {a b R : ℝ}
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

theorem rms_damped_energy_vanishes {E q : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq : Tendsto q atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, 0 ≤ E t ∧ DifferentiableAt ℝ E t ∧
      deriv E t ≤ -a * E t + q t * Real.sqrt (E t)) :
    Tendsto E atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro z hz
    filter_upwards [h] with t ht using hz.trans_le ht.1
  · intro z hz
    let b := z / 2
    have hb : 0 < b := half_pos hz
    have ha₂ : 0 < a / 2 := half_pos ha
    have hqsmall := (tendsto_order.mp hq).2 (a * Real.sqrt b)
      (mul_pos ha (Real.sqrt_pos.2 hb))
    have hg : ∀ᶠ t in atTop, DifferentiableAt ℝ E t ∧
        deriv E t ≤ -(a/2) * (E t - b) := by
      filter_upwards [h, hqsmall] with t ht hqt
      have hy : 2 * Real.sqrt b * Real.sqrt (E t) ≤ b + E t := by
        nlinarith only [sq_nonneg (Real.sqrt b - Real.sqrt (E t)),
          Real.sq_sqrt hb.le, Real.sq_sqrt ht.1]
      refine ⟨ht.2.1, ?_⟩
      nlinarith only [ht.2.2, mul_le_mul_of_nonneg_right hqt.le (Real.sqrt_nonneg (E t)),
        mul_le_mul_of_nonneg_left hy ha.le]
    obtain ⟨R, hR⟩ := eventually_atTop.1 hg
    have hcomp := rms_compare (fun t ht => (hR t ht).1)
      (fun t ht => (hR t ht.le).2)
    have hray : Tendsto (fun t : ℝ => (a/2)*t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop ha₂ tendsto_id
    have hexp : Tendsto (fun t : ℝ => Real.exp (-((a/2)*t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hray)
    let L := (E R - b) * Real.exp ((a/2)*R)
    have hterm : Tendsto (fun t : ℝ => L * Real.exp (-((a/2)*t))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hexp.const_mul L
    filter_upwards [eventually_ge_atTop R, (tendsto_order.mp hterm).2 b hb] with t ht hlt
    change (E R - b) * Real.exp ((a/2)*R) * Real.exp (-((a/2)*t)) < b at hlt
    linarith only [hcomp t ht, hlt, show z = b + b by dsimp [b]; ring]
```
