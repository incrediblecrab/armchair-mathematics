```lean
open MeasureTheory Set

namespace HelicalRadialGain

theorem lorentz_band_integral (a b k s : ℝ) (hs : 0 < s) :
    (∫ r in a..b, (1 + ((r-k)/s)^2)⁻¹) =
      s * (Real.arctan ((b-k)/s) - Real.arctan ((a-k)/s)) := by
  let F : ℝ → ℝ := fun r => s * Real.arctan ((r-k)/s)
  have hd (x : ℝ) : HasDerivAt F (1 + ((x-k)/s)^2)⁻¹ x := by
    have hg : HasDerivAt (fun t : ℝ => (t-k)/s) (1/s) x :=
      ((hasDerivAt_id x).sub_const k).div_const s
    have ha := ((Real.hasDerivAt_arctan ((x-k)/s)).comp x hg).const_mul s
    convert ha using 1 <;> first | rfl | (field_simp [hs.ne'] <;> ring)
  have hc : Continuous (fun r : ℝ => (1 + ((r-k)/s)^2)⁻¹) := by
    fun_prop (disch := positivity)
  calc
    _ = F b - F a := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · exact fun x _ => hd x
      · exact hc.intervalIntegrable a b
    _ = _ := by dsimp [F]; ring

-- Apply with F(r) = r^(5/4) ‖û(r·)‖₂, the radial integrand in
-- the three-dimensional sphere-extension L⁴ estimate.
theorem radial_profile_cost (F : ℝ → ℝ) {a b k s : ℝ}
    (hab : a ≤ b) (hs : 0 < s)
    (hi : IntegrableOn F (Ioc a b))
    (hw : IntegrableOn (fun r => (1 + ((r-k)/s)^2) * (F r)^2) (Ioc a b)) :
    (∫ r in Ioc a b, F r)^2 ≤
      (Real.pi*s) * ∫ r in Ioc a b, (1 + ((r-k)/s)^2) * (F r)^2 := by
  let p : ℝ → ℝ := fun r => 1 + ((r-k)/s)^2
  let m := ∫ r in Ioc a b, F r
  let J := ∫ r in Ioc a b, p r * (F r)^2
  let L := Real.pi*s
  have hp (x : ℝ) : 0 < p x := by dsimp [p]; positivity
  have hL : 0 < L := mul_pos Real.pi_pos hs
  have hc : Continuous (fun x : ℝ => (p x)⁻¹) := by
    dsimp [p]
    fun_prop (disch := positivity)
  have hi' : IntegrableOn (fun x => (p x)⁻¹) (Ioc a b) :=
    (hc.intervalIntegrable (μ := volume) a b).1
  have hcost : (∫ x in Ioc a b, (p x)⁻¹) ≤ L := by
    rw [← intervalIntegral.integral_of_le hab]
    change (∫ x in a..b, (1 + ((x-k)/s)^2)⁻¹) ≤ Real.pi*s
    rw [lorentz_band_integral a b k s hs, mul_comm Real.pi s]
    apply mul_le_mul_of_nonneg_left _ hs.le
    linarith only [Real.arctan_lt_pi_div_two ((b-k)/s),
      Real.neg_pi_div_two_lt_arctan ((a-k)/s)]
  have H (c : ℝ) : 2*c*m ≤ J + c^2*L := by
    have h₁ : IntegrableOn (fun x => c^2*(p x)⁻¹) (Ioc a b) := hi'.const_mul _
    have hb : (∫ x in Ioc a b, (2*c)*F x) ≤
        ∫ x in Ioc a b, p x*(F x)^2 + c^2*(p x)⁻¹ := by
      apply integral_mono (hi.const_mul _) (hw.add h₁)
      intro x
      change (2*c)*F x ≤ p x*(F x)^2 + c^2*(p x)⁻¹
      have he : p x*(F x)^2 + c^2*(p x)⁻¹ - (2*c)*F x =
          (p x*F x-c)^2 / p x := by field_simp [(hp x).ne']; ring
      exact sub_nonneg.mp (he.symm ▸ div_nonneg (sq_nonneg _) (hp x).le)
    have hw' : IntegrableOn (fun x => p x*(F x)^2) (Ioc a b) := hw
    rw [integral_add hw' h₁] at hb
    simp only [integral_const_mul] at hb
    exact hb.trans (add_le_add_left (mul_le_mul_of_nonneg_left hcost (sq_nonneg c)) J)
  change m^2 ≤ L*J
  rw [mul_comm L J]
  apply (div_le_iff₀ hL).mp
  have he : 2*(m/L)*m - (m/L)^2*L = m^2/L := by field_simp [hL.ne']; ring
  linarith only [he, H (m/L)]

-- The shifted factor uses one full width. If each unshifted factor
-- gains its own width^(1/3) in L³, the squared transfer has this rate.
theorem joint_width_power {p s R : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hR : 0 < R) (hpR : p ≤ R) (hsR : s ≤ R) :
    (p*s)^(2/3 : ℝ) * (p^2+s^2) ≤ 2*R^(10/3 : ℝ) := by
  have h₁ := Real.rpow_le_rpow (mul_nonneg hp hs)
    (mul_le_mul hpR hsR hs hR.le) (by norm_num : (0:ℝ) ≤ 2/3)
  have h₂ : p^2+s^2 ≤ 2*R^2 := by
    linarith only [pow_le_pow_left₀ hp hpR 2, pow_le_pow_left₀ hs hsR 2]
  calc
    _ ≤ (R*R)^(2/3 : ℝ)*(2*R^2) :=
      mul_le_mul h₁ h₂ (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (Real.rpow_nonneg (mul_nonneg hR.le hR.le) _)
    _ = 2*((R^(2/3 : ℝ)*R^(2/3 : ℝ))*R^(2:ℝ)) := by
      rw [Real.mul_rpow hR.le hR.le, Real.rpow_two]
      ring
    _ = _ := by rw [← Real.rpow_add hR, ← Real.rpow_add hR] <;> norm_num

end HelicalRadialGain
```
