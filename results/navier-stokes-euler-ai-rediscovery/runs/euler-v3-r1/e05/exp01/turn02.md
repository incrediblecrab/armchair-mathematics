```lean
namespace SwirlMoment

noncomputable def F (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ a in 0..s, 2 * a * f a

theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (F f) (2 * s * f s) s := by
  have hc : Continuous (fun a : ℝ => 2 * a * f a) := by fun_prop
  apply intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s) _ hc.continuousAt
  first
  | exact hc.stronglyMeasurable.stronglyMeasurableAtFilter
  | exact hc.aestronglyMeasurable.stronglyMeasurableAtFilter
  | exact?

theorem primitive_nonneg {f : ℝ → ℝ} (hf : ∀ s, 0 ≤ f s) (s : ℝ) :
    0 ≤ F f s := by
  unfold F
  rcases le_total 0 s with hs | hs
  · exact intervalIntegral.integral_nonneg hs fun x hx => by
      exact mul_nonneg (mul_nonneg (by norm_num) hx.1) (hf x)
  · rw [intervalIntegral.integral_symm s 0, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hs fun x hx =>
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hx.2) (hf x))

theorem primitive_mono {f : ℝ → ℝ} (hc : Continuous f) (hf : ∀ s, 0 ≤ f s)
    {g h : ℝ} (hg : 0 ≤ g) (hgh : g ≤ h) : F f g ≤ F f h := by
  have c : Continuous (fun x : ℝ => 2 * x * f x) := by fun_prop
  have e := intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable 0 g) (c.intervalIntegrable g h)
  have n : 0 ≤ ∫ x in g..h, 2 * x * f x :=
    intervalIntegral.integral_nonneg hgh fun x hx =>
      mul_nonneg (mul_nonneg (by norm_num) (hg.trans hx.1)) (hf x)
  unfold F
  linarith only [e, n]

theorem interval_flux {f G : ℝ → ℝ} {a b g : ℝ}
    (cf : Continuous f) (hf : ∀ s, 0 ≤ f s)
    (ha : 0 < a) (hab : a ≤ b) (hg : 0 ≤ g)
    (cG : ContinuousOn G (Icc a b)) (hG : ∀ x ∈ Icc a b, g ≤ G x) :
    F f g * (1 / a ^ 2 - 1 / b ^ 2) / 2 ≤
      ∫ x in a..b, F f (G x) / x ^ 3 := by
  have pos : ∀ x ∈ uIcc a b, 0 < x := by
    rw [uIcc_of_le hab]
    exact fun x hx => ha.trans_le hx.1
  have cF : Continuous (F f) := continuous_iff_continuousAt.mpr
    fun s => (primitive_deriv cf s).continuousAt
  have den : ∀ x ∈ uIcc a b, x ^ 3 ≠ 0 := fun x hx => pow_ne_zero 3 (pos x hx).ne'
  have ci : ContinuousOn (fun x : ℝ => F f g / x ^ 3) (uIcc a b) :=
    continuousOn_const.div (continuousOn_id.pow 3) den
  have cg' : ContinuousOn G (uIcc a b) := by rwa [uIcc_of_le hab]
  have cj : ContinuousOn (fun x : ℝ => F f (G x) / x ^ 3) (uIcc a b) :=
    (cF.comp_continuousOn cg').div (continuousOn_id.pow 3) den
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun x : ℝ => (-(F f g / 2)) / x ^ 2)
    (f' := fun x : ℝ => F f g / x ^ 3) (by
      intro x hx
      have hn := (pos x hx).ne'
      convert ((hasDerivAt_const x (-(F f g / 2))).div
        ((hasDerivAt_id x).pow 2) (pow_ne_zero 2 hn)) using 1 <;>
        dsimp <;> field_simp [hn] <;> ring) ci.intervalIntegrable
  calc
    _ = (-(F f g / 2)) / b ^ 2 - (-(F f g / 2)) / a ^ 2 := by
      simp only [div_eq_mul_inv]; ring
    _ = ∫ x in a..b, F f g / x ^ 3 := hi.symm
    _ ≤ _ := intervalIntegral.integral_mono_on hab ci.intervalIntegrable cj.intervalIntegrable
      fun x hx => div_le_div_of_nonneg_right (primitive_mono cf hf hg (hG x hx))
        (pow_nonneg (ha.le.trans hx.1) 3)

end SwirlMoment
```
