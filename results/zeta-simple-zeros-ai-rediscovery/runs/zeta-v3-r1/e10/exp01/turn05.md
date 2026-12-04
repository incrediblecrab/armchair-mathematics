```lean
namespace SelectorKernel

open Filter Topology MeasureTheory

noncomputable section

def kernel (h x : ℝ) := Real.log (1 + h^2/x^2)

def primitive (h x : ℝ) :=
  x * Real.log (x^2+h^2) - 2*(x*Real.log x) + 2*h*Real.arctan (x/h)

theorem log_split {h x : ℝ} (hh : 0 < h) (hx : x ≠ 0) :
    kernel h x = Real.log (x^2+h^2) - 2*Real.log x := by
  unfold kernel
  rw [show 1+h^2/x^2 = (x^2+h^2)/x^2 by field_simp [hx]]
  rw [Real.log_div (by positivity) (pow_ne_zero 2 hx), Real.log_pow]
  norm_num

theorem primitive_deriv {h x : ℝ} (hh : 0 < h) (hx : x ≠ 0) :
    HasDerivAt (primitive h) (kernel h x) x := by
  have hq : HasDerivAt (fun y : ℝ => y^2+h^2) (2*x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (h^2)
  have hq0 : x^2+h^2 ≠ 0 := by positivity
  have ha := (Real.hasDerivAt_arctan (x/h)).comp x ((hasDerivAt_id x).div_const h)
  have hd := (((hasDerivAt_id x).mul (hq.log hq0)).sub
    (((hasDerivAt_id x).mul (Real.hasDerivAt_log hx)).const_mul 2)).add
    (ha.const_mul (2*h))
  rw [log_split hh hx]
  convert hd using 1 <;> first | rfl | (dsimp; field_simp [hx, hh.ne', hq0] <;> ring)

theorem kernel_bounds (h x : ℝ) : 0 ≤ kernel h x ∧ kernel h x ≤ h^2/x^2 := by
  unfold kernel
  have hq : 0 ≤ h^2/x^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact ⟨Real.log_nonneg (by linarith),
    by simpa using Real.log_le_sub_one_of_pos (show 0 < 1+h^2/x^2 by linarith)⟩

theorem continuous_primitive {h : ℝ} (hh : 0 < h) : Continuous (primitive h) := by
  have hc : Continuous (fun x : ℝ => x^2+h^2) :=
    (continuous_id.pow 2).add continuous_const
  have hq : Continuous (fun x : ℝ => Real.log (x^2+h^2)) :=
    hc.log (fun x => (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hh)).ne')
  exact ((continuous_id.mul hq).sub (continuous_const.mul Real.continuous_mul_log)).add
    (continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const h)))

theorem primitive_atTop {h : ℝ} (hh : 0 < h) :
    Tendsto (primitive h) atTop (𝓝 (h*Real.pi)) := by
  have hk : Tendsto (fun x : ℝ => x*kernel h x) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℝ => 0)
      (h := fun x : ℝ => h^2/x) tendsto_const_nhds (tendsto_id.const_div_atTop _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact mul_nonneg hx.le (kernel_bounds h x).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      calc
        _ ≤ x*(h^2/x^2) := mul_le_mul_of_nonneg_left (kernel_bounds h x).2 hx.le
        _ = _ := by field_simp [hx.ne'] <;> ring
  have ha : Tendsto (fun x : ℝ => Real.arctan (x/h)) atTop (𝓝 (Real.pi/2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_div_const hh)
  have he : primitive h =ᶠ[atTop] fun x : ℝ => x*kernel h x + 2*h*Real.arctan (x/h) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [primitive, log_split hh hx.ne']
    ring
  have ht : Tendsto (fun x : ℝ => x*kernel h x + 2*h*Real.arctan (x/h)) atTop
      (𝓝 (0+2*h*(Real.pi/2))) := hk.add (ha.const_mul (2*h))
  rw [show 0+2*h*(Real.pi/2) = h*Real.pi by ring] at ht
  exact ht.congr' he.symm

theorem right_tail {h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a) :
    (∫ x in Ioi a, kernel h x) = h*Real.pi - primitive h a := by
  apply integral_Ioi_of_hasDerivAt_of_nonneg (continuous_primitive hh).continuousWithinAt
    (fun x hx => primitive_deriv hh ((ha.trans_lt hx).ne'))
    (fun x _ => (kernel_bounds h x).1) (primitive_atTop hh)

theorem reflected_tail (h a : ℝ) :
    (∫ x in Iic (-a), kernel h x) = ∫ x in Ioi a, kernel h x := by
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
    ← integral_indicator measurableSet_Ioi]
  calc
    _ = ∫ x : ℝ, (Ioi a).indicator (kernel h) (-x) := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : a < -x
      · have hy : x < -a := by linarith
        simp [Set.indicator, hx, hy, kernel]
      · have hy : ¬ x < -a := by linarith
        simp [Set.indicator, hx, hy]
    _ = _ := integral_neg_eq_self _ _

theorem half_integrals {h : ℝ} (hh : 0 < h) :
    (∫ x in Ioi (0 : ℝ), kernel h x) = h*Real.pi ∧
    (∫ x in Iic (0 : ℝ), kernel h x) = h*Real.pi := by
  have hr : (∫ x in Ioi (0 : ℝ), kernel h x) = h*Real.pi := by
    simpa [primitive] using right_tail hh (le_refl (0 : ℝ))
  exact ⟨hr, by simpa using (reflected_tail h 0).trans hr⟩

theorem integrable_kernel {h : ℝ} (hh : 0 < h) : Integrable (kernel h) := by
  have hi {s : Set ℝ} (hs : (∫ x in s, kernel h x) = h*Real.pi) :
      IntegrableOn (kernel h) s := by
    by_contra hn
    rw [integral_undef hn] at hs
    exact (mul_pos hh Real.pi_pos).ne' hs.symm
  obtain ⟨hr, hl⟩ := half_integrals hh
  have H : IntegrableOn (kernel h) (Iic (0 : ℝ) ∪ (Iic (0 : ℝ))ᶜ) :=
    (hi hl).union (by simpa only [compl_Iic] using hi hr)
  simpa using H

theorem scalar_integral {h : ℝ} (hh : 0 < h) :
    (∫ x : ℝ, Real.log (1+h^2/x^2)) = 2*Real.pi*h := by
  obtain ⟨hr, hl⟩ := half_integrals hh
  have H := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic (integrable_kernel hh)
  rw [compl_Iic, hr, hl] at H
  change (∫ x : ℝ, kernel h x) = _
  linarith

theorem window_mass {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) :
    (∫ x in Ioc (-b) a, kernel h x) = primitive h a + primitive h b := by
  have H := integral_add_compl (s := Iic a) measurableSet_Iic (integrable_kernel hh)
  rw [compl_Iic, right_tail hh ha] at H
  have H' := H.trans (scalar_integral hh)
  have hs : Ioc (-b) a = Iic a \ Iic (-b) := by
    ext x
    simp [and_comm]
  have hba : Iic (-b) ⊆ Iic a := by
    intro x hx
    exact (show x ≤ -b from hx).trans (show -b ≤ a by linarith)
  rw [hs, setIntegral_diff measurableSet_Iic (integrable_kernel hh).integrableOn hba,
    reflected_tail h b, right_tail hh hb]
  linarith only [H']

theorem primitive_div_at_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun h : ℝ => primitive h a / h) (𝓝[>] 0) (𝓝 Real.pi) := by
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hid : Tendsto (fun h : ℝ => h/a) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => h/a) := continuous_id.div_const a
    simpa only [zero_div] using (hc.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hk : Tendsto (fun h : ℝ => a*kernel h a/h) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℝ => 0)
      (h := fun h : ℝ => h/a) tendsto_const_nhds hid
    · filter_upwards [hpos] with h hh
      exact div_nonneg (mul_nonneg ha.le (kernel_bounds h a).1) hh.le
    · filter_upwards [hpos] with h hh
      calc
        _ ≤ a*(h^2/a^2)/h := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (kernel_bounds h a).2 ha.le) hh.le
        _ = _ := by field_simp [ha.ne', hh.ne'] <;> ring
  have har : Tendsto (fun h : ℝ => Real.arctan (h/a)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.arctan_zero] using (Real.continuous_arctan.tendsto (0 : ℝ)).comp hid
  have ht : Tendsto (fun h : ℝ => a*kernel h a/h + Real.pi - 2*Real.arctan (h/a))
      (𝓝[>] 0) (𝓝 (0+Real.pi-2*0)) :=
    (hk.add tendsto_const_nhds).sub (har.const_mul 2)
  have he : (fun h : ℝ => primitive h a/h) =ᶠ[𝓝[>] 0]
      fun h => a*kernel h a/h + Real.pi - 2*Real.arctan (h/a) := by
    filter_upwards [hpos] with h hh
    rw [primitive, log_split hh ha.ne', show a/h = (h/a)⁻¹ by simp,
      Real.arctan_inv_of_pos (div_pos hh ha)]
    field_simp [hh.ne'] <;> ring
  simpa only [zero_add, mul_zero, sub_zero] using ht.congr' he.symm

theorem translated_window {u r v : ℝ} (hu : u < r) (hv : r < v) :
    Tendsto (fun h : ℝ => (∫ t in u..v, kernel h (t-r))/h)
      (𝓝[>] 0) (𝓝 (2*Real.pi)) := by
  have ha := sub_pos.mpr hv
  have hb := sub_pos.mpr hu
  have H := (primitive_div_at_zero ha).add (primitive_div_at_zero hb)
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have he : (fun h : ℝ => primitive h (v-r)/h + primitive h (r-u)/h) =ᶠ[𝓝[>] 0]
      fun h => (∫ t in u..v, kernel h (t-r))/h := by
    filter_upwards [hpos] with h hh
    rw [intervalIntegral.integral_comp_sub_right (a := u) (b := v) (kernel h) r,
      intervalIntegral.integral_of_le (show u-r ≤ v-r by linarith),
      show u-r = -(r-u) by ring, window_mass ha.le hb.le hh]
    ring
  simpa only [two_mul] using H.congr' he

def logMod (x y : ℝ) := Real.log ‖(x : ℂ) + (y : ℂ)*Complex.I‖

theorem twice_logMod (x y : ℝ) : 2*logMod x y = Real.log (x^2+y^2) := by
  have hs : ‖(x : ℂ) + (y : ℂ)*Complex.I‖^2 = x^2+y^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, pow_two]
  rw [← hs, Real.log_pow] <;> norm_num [logMod]

theorem log_factor_window {u r v : ℝ} (hu : u < r) (hv : r < v) :
    Tendsto (fun h : ℝ => (∫ t in u..v,
      logMod (t-r) h + logMod (t-r) (-h) - 2*logMod (t-r) 0)/h)
      (𝓝[>] 0) (𝓝 (2*Real.pi)) := by
  have hx : ∀ᵐ t : ℝ ∂volume, t ≠ r := by
    rw [ae_iff]
    simp
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  apply (translated_window hu hv).congr'
  filter_upwards [hpos] with h hh
  rw [intervalIntegral.integral_of_le (hu.trans hv).le,
    intervalIntegral.integral_of_le (hu.trans hv).le]
  congr 1
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [hx] with t ht
  have hp := twice_logMod (t-r) h
  have hn := twice_logMod (t-r) (-h)
  rw [show (-h)^2 = h^2 by ring] at hn
  have hz : 2*logMod (t-r) 0 = 2*Real.log (t-r) := by
    simpa [Real.log_pow] using twice_logMod (t-r) 0
  rw [log_split hh (sub_ne_zero.mpr ht)]
  linarith only [hp, hn, hz]

end
end SelectorKernel
```
