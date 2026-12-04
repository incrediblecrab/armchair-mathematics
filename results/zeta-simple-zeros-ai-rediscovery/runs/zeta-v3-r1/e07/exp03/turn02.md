```lean
namespace LaplaceCutoff

open Filter MeasureTheory
open scoped Topology

theorem summable_minorant {ι : Type*} (w : ι → ℝ) (mark cut : ι → Prop)
    [DecidablePred mark] [DecidablePred cut]
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∀ i, w i ≤ 1)
    (htail : ∀ i, ¬cut i → 32 * w i ≤ 1) (hs : Summable w)
    (hc : Summable (fun i => if mark i ∧ cut i then (1 : ℝ) else 0)) :
    32 * (∑' i, if mark i then (w i)^2 else 0) ≤
      (∑' i, w i) + 31 * (∑' i, if mark i ∧ cut i then (1 : ℝ) else 0) := by
  let f := fun i => if mark i then (w i)^2 else 0
  let c := fun i => if mark i ∧ cut i then (1 : ℝ) else 0
  have hf : Summable f := Summable.of_nonneg_of_le
    (fun i => by dsimp [f]; split_ifs <;> positivity)
    (fun i => by
      by_cases hm : mark i
      · simp only [f, if_pos hm]
        nlinarith [mul_nonneg (hw i) (sub_nonneg.mpr (hw₁ i))]
      · simpa [f, hm] using hw i) hs
  have hpt (i : ι) : 32 * f i ≤ w i + 31 * c i := by
    by_cases hm : mark i
    · by_cases hi : cut i
      · simp only [f, c, if_pos hm, if_pos (And.intro hm hi)]
        nlinarith [mul_nonneg (sub_nonneg.mpr (hw₁ i))
          (show 0 ≤ 32 * w i + 31 by linarith [hw i])]
      · simp [f, c, hm, hi]
        nlinarith [mul_nonneg (sub_nonneg.mpr (htail i hi)) (hw i)]
    · simpa [f, c, hm] using hw i
  have hc' : Summable c := hc
  have h := (hf.mul_left 32).tsum_le_tsum hpt (hs.add (hc'.mul_left 31))
  change 32 * (∑' i, f i) ≤ (∑' i, w i) + 31 * ∑' i, c i
  simpa only [hs.tsum_add (hc'.mul_left 31), tsum_mul_left] using h

theorem count_dilate_limit (N : ℝ → ℝ) {A x : ℝ} (hA : 0 < A) (hx : 0 < x)
    (hN : Tendsto (fun T => N T / (A * T * Real.log T)) atTop (𝓝 1)) :
    Tendsto (fun T => N (T*x) / (A*T*Real.log T)) atTop (𝓝 x) := by
  have hdil : Tendsto (fun T : ℝ => T*x) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b/x)] with T hT
    exact (div_le_iff₀ hx).mp hT
  have hlog : Tendsto (fun T : ℝ => Real.log x / Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hp : Tendsto (fun T => (N (T*x) / (A*(T*x)*Real.log (T*x))) *
      (x * (1 + Real.log x / Real.log T))) atTop (𝓝 x) := by
    simpa [Function.comp_def] using
      (hN.comp hdil).mul ((tendsto_const_nhds (x := x)).mul
        ((tendsto_const_nhds (x := (1:ℝ))).add hlog))
  apply hp.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),
    hdil.eventually (eventually_gt_atTop (1:ℝ))] with T hT hTx
  change 1 < T*x at hTx
  have ht : 0 < T := by linarith
  have h₁ := (Real.log_pos hT).ne'
  have h₂ := (Real.log_pos hTx).ne'
  field_simp [hA.ne', ht.ne', hx.ne', h₁, h₂]
  <;> rw [Real.log_mul ht.ne' hx.ne']
  <;> ring

end LaplaceCutoff

open MeasureTheory in
#find IntegrableOn (fun x : ℝ => x ^ _ * Real.exp _) (Ioi _)
open MeasureTheory in
#find IntegrableOn (fun x : ℝ => Real.exp (_ * x)) (Ioi _)
open MeasureTheory in
#find ∫ x in Ioi _, Real.exp (_ * x) = _
open MeasureTheory in
#find ∫ x in Ioi _, x ^ _ * Real.exp _ = _
#check MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
#check Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero
#check Real.log_le_sub_one_of_pos
```
