```lean
namespace ShellCore

theorem initial_pressure_rows {b : ℝ} (hb : 1 < b) {χ q f h : ℝ → ℝ}
    (dχ : ∀ r ∈ uIcc (1 : ℝ) b, HasDerivAt χ (q r) r)
    (cq : ContinuousOn q (uIcc (1 : ℝ) b)) (χ₁ : χ 1 = 1) (χb : χ b = 0)
    (hf : ∀ r ∈ uIcc (1 : ℝ) b, f r = r * χ r)
    (hh : ∀ r ∈ uIcc (1 : ℝ) b, h r = (3*r*χ r + r^2*q r)/6) :
    107/140 + (∫ r in (1 : ℝ)..b, (24/35)*f r*(f r - 2*h r)/r^3) = 123/140 ∧
    8/(21*(b^2-1)) ≤ ∫ r in (1 : ℝ)..b, (12/7)*(f r - 2*h r)^2/r^5 := by
  have rp (r : ℝ) (hr : r ∈ uIcc (1 : ℝ) b) : 0 < r := by
    rw [uIcc_of_le hb.le] at hr
    exact zero_lt_one.trans_le hr.1
  have cχ : ContinuousOn χ (uIcc (1 : ℝ) b) :=
    fun r hr => (dχ r hr).continuousAt.continuousWithinAt
  have row₂ : (∫ r in (1 : ℝ)..b, (24/35)*f r*(f r - 2*h r)/r^3) =
      ∫ r in (1 : ℝ)..b, (-8/35)*χ r*q r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [hf r hr, hh r hr]
    field_simp [(rp r hr).ne'] <;> ring
  have row₄ : (∫ r in (1 : ℝ)..b, (12/7)*(f r - 2*h r)^2/r^5) =
      ∫ r in (1 : ℝ)..b, (4/21)*(q r^2/r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [hf r hr, hh r hr]
    field_simp [(rp r hr).ne'] <;> ring
  constructor
  · have dP (r : ℝ) (hr : r ∈ uIcc (1 : ℝ) b) :
        HasDerivAt (fun y => (-4/35 : ℝ)*χ y^2) ((-8/35)*χ r*q r) r := by
      convert ((dχ r hr).pow 2).const_mul (-4/35 : ℝ) using 1 <;>
        first | rfl | (norm_num <;> ring)
    have ci : ContinuousOn (fun r => (-8/35 : ℝ)*χ r*q r) (uIcc (1 : ℝ) b) :=
      (continuousOn_const.mul cχ).mul cq
    rw [row₂, intervalIntegral.integral_eq_sub_of_hasDerivAt dP ci.intervalIntegrable]
    norm_num [χ₁, χb]
  · let k : ℝ := 2/(b^2-1)
    have hden : 0 < b^2-1 := by nlinarith only [sq_nonneg (b-1), hb]
    have dF (r : ℝ) (hr : r ∈ uIcc (1 : ℝ) b) :
        HasDerivAt (fun y => (-2*k)*χ y - (k^2/2)*y^2)
          ((-2*k)*q r - k^2*r) r := by
      convert ((dχ r hr).const_mul (-2*k)).sub
        (((hasDerivAt_id r).pow 2).const_mul (k^2/2)) using 1 <;>
        first | rfl | (norm_num <;> ring)
    have cD : ContinuousOn (fun r => (-2*k)*q r - k^2*r) (uIcc (1 : ℝ) b) :=
      (continuousOn_const.mul cq).sub (continuousOn_const.mul continuousOn_id)
    have cQ : ContinuousOn (fun r => q r^2/r) (uIcc (1 : ℝ) b) :=
      (cq.pow 2).div continuousOn_id (fun r hr => (rp r hr).ne')
    have step : (∫ r in (1 : ℝ)..b, (-2*k)*q r - k^2*r) ≤
        ∫ r in (1 : ℝ)..b, q r^2/r := by
      apply intervalIntegral.integral_mono_on hb.le cD.intervalIntegrable cQ.intervalIntegrable
      intro r hr
      apply (le_div_iff₀ (zero_lt_one.trans_le hr.1)).2
      nlinarith only [sq_nonneg (q r + k*r)]
    have endpoint :
        ((-2*k)*χ b - (k^2/2)*b^2) - ((-2*k)*χ 1 - (k^2/2)*1^2) = k := by
      rw [χ₁, χb]
      dsimp [k]
      field_simp [hden.ne'] <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dF cD.intervalIntegrable, endpoint] at step
    rw [row₄, intervalIntegral.integral_const_mul]
    calc
      8/(21*(b^2-1)) = (4/21)*k := by dsimp [k]; field_simp [hden.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left step (by norm_num)

end ShellCore
```
