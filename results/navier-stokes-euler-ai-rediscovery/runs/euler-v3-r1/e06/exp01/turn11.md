```lean
namespace VortexTube

theorem centered_deriv (S q : ℝ) :
    HasDerivAt (fun x : ℝ => S / 2 - x) (-1) q := by
  convert (hasDerivAt_const q (S / 2)).sub (hasDerivAt_id q) using 1 <;>
    first | rfl | norm_num [Pi.sub_def, id]

theorem cutoff_moment {χ d : ℝ → ℝ} {S : ℝ}
    (hχ : ∀ q ∈ uIcc 0 S, HasDerivAt χ (d q) q)
    (cd : ContinuousOn d (uIcc 0 S)) (h₀ : χ 0 = 0) (hS : χ S = 0) :
    (∫ q in 0..S, (S / 2 - q) * d q) = ∫ q in 0..S, χ q := by
  have cχ : ContinuousOn χ (uIcc 0 S) :=
    fun q hq => (hχ q hq).continuousAt.continuousWithinAt
  have cm : ContinuousOn (fun q : ℝ => (S / 2 - q) * d q) (uIcc 0 S) :=
    (continuousOn_const.sub continuousOn_id).mul cd
  have hd (q : ℝ) (hq : q ∈ uIcc 0 S) :
      HasDerivAt (fun x => (S / 2 - x) * χ x) ((S / 2 - q) * d q - χ q) q := by
    convert (centered_deriv S q).mul (hχ q hq) using 1 <;> first | rfl | ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cm.sub cχ).intervalIntegrable
  rw [intervalIntegral.integral_sub cm.intervalIntegrable cχ.intervalIntegrable] at he
  simpa only [hS, h₀, mul_zero, sub_zero, sub_eq_zero] using he

theorem centered_second_moment (S : ℝ) :
    (∫ q in 0..S, (S / 2 - q) ^ 2) = S ^ 3 / 12 := by
  have hd (q : ℝ) (_ : q ∈ uIcc 0 S) :
      HasDerivAt (fun x : ℝ => (-1 / 3 : ℝ) * (S / 2 - x) ^ 3) ((S / 2 - q) ^ 2) q := by
    convert ((centered_deriv S q).pow 3).const_mul (-1 / 3 : ℝ) using 1 <;>
      first | rfl | (norm_num <;> ring)
  have hc : Continuous (fun q : ℝ => (S / 2 - q) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 S)]
  ring

theorem cutoff_efficiency {χ d : ℝ → ℝ} {S : ℝ} (hS : 0 < S)
    (hχ : ∀ q ∈ uIcc 0 S, HasDerivAt χ (d q) q)
    (cd : ContinuousOn d (uIcc 0 S)) (ha : χ 0 = 0) (hb : χ S = 0) :
    (∫ q in 0..S, χ q) ^ 2 ≤ S ^ 3 / 12 * ∫ q in 0..S, (d q) ^ 2 := by
  let A := ∫ q in 0..S, χ q
  let M := S ^ 3 / 12
  let m := fun q : ℝ => S / 2 - q
  have cm : ContinuousOn m (uIcc 0 S) := continuousOn_const.sub continuousOn_id
  have hm : 0 < M := by dsimp [M]; positivity
  have hmd : (∫ q in 0..S, m q * d q) = A := cutoff_moment hχ cd ha hb
  have hmm : (∫ q in 0..S, m q ^ 2) = M := centered_second_moment S
  let f := fun q => M ^ 2 * d q ^ 2
  let g := fun q => (2 * M * A) * (m q * d q)
  let h := fun q => A ^ 2 * m q ^ 2
  have cf : ContinuousOn f (uIcc 0 S) := continuousOn_const.mul (cd.pow 2)
  have cg : ContinuousOn g (uIcc 0 S) := continuousOn_const.mul (cm.mul cd)
  have ch : ContinuousOn h (uIcc 0 S) := continuousOn_const.mul (cm.pow 2)
  have hn : 0 ≤ ∫ q in 0..S, (f q - g q) + h q := by
    apply intervalIntegral.integral_nonneg hS.le
    intro q _
    dsimp [f, g, h]
    nlinarith only [sq_nonneg (M * d q - A * m q)]
  have iSub : IntervalIntegrable (fun q => f q - g q) volume 0 S :=
    cf.intervalIntegrable.sub cg.intervalIntegrable
  rw [intervalIntegral.integral_add iSub ch.intervalIntegrable,
    intervalIntegral.integral_sub cf.intervalIntegrable cg.intervalIntegrable] at hn
  dsimp only [f, g, h] at hn
  simp only [intervalIntegral.integral_const_mul, hmd, hmm] at hn
  change A ^ 2 ≤ M * ∫ q in 0..S, d q ^ 2
  by_contra! hbad
  nlinarith only [hn, mul_pos hm (sub_pos.mpr hbad)]

end VortexTube
```
