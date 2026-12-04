```lean
theorem mobius_kernel_re_lower {w : ℂ} {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hw : ‖w‖ ≤ r) : -(r / (1 + r)) ≤ (w / (1 - w)).re := by
  have hn : (1 : ℂ) - w ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hw
    linarith
  have hd : 0 < Complex.normSq (1 - w) := by
    rw [← Complex.sq_norm]
    exact pow_pos (norm_pos_iff.mpr hn) _
  have hid : (w / (1 - w)).re * Complex.normSq (1 - w) =
      w.re - Complex.normSq w := by
    rw [Complex.div_re]
    field_simp [hd.ne'] <;>
      simp [Complex.sub_re, Complex.sub_im, Complex.normSq_apply] <;> ring
  have hden : Complex.normSq (1 - w) = 1 - 2 * w.re + Complex.normSq w := by
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] <;> ring
  have hx : -r ≤ w.re := (abs_le.mp ((Complex.abs_re_le_norm w).trans hw)).1
  have ht : Complex.normSq w ≤ r ^ 2 := by
    rw [← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg w) hw 2
  have hp : 0 < 1 + r := by linarith
  rw [← neg_div, div_le_iff₀ hp]
  apply (mul_le_mul_iff_left₀ hd).mp
  rw [mul_right_comm _ (1 + r), hid, hden]
  nlinarith only [ht, mul_nonneg (sub_nonneg.mpr hr1.le) (show 0 ≤ w.re + r by linarith)]

noncomputable def mobiusDiskKernel (x : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-(x : ℂ) * (w / (1 - w)))

theorem mobius_kernel_norm_le {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hr1 : r < 1)
    {w : ℂ} (hw : ‖w‖ ≤ r) :
    ‖mobiusDiskKernel x w‖ ≤ Real.exp (x * (r / (1 + r))) := by
  rw [mobiusDiskKernel, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
  have h := mul_le_mul_of_nonneg_left (mobius_kernel_re_lower hr hr1 hw) hx
  linarith

noncomputable def mobiusDiskCoeff (k : ℕ) (x : ℝ) : ℂ :=
  iteratedDeriv k (mobiusDiskKernel x) 0 / (k.factorial : ℂ)

theorem mobius_kernel_coeff_bound (k : ℕ) {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r)
    (hr1 : r < 1) :
    ‖mobiusDiskCoeff k x‖ ≤ Real.exp (x * (r / (1 + r))) / r ^ k := by
  have hd (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) r) :
      DifferentiableAt ℂ (mobiusDiskKernel x) w := by
    have hn : (1 : ℂ) - w ≠ 0 := by
      intro he
      have h := Metric.mem_closedBall.mp hw
      rw [← sub_eq_zero.mp he, dist_zero_right, norm_one] at h
      linarith
    unfold mobiusDiskKernel
    fun_prop (disch := assumption)
  have hc : DiffContOnCl ℂ (mobiusDiskKernel x) (Metric.ball 0 r) := by
    refine ⟨fun w hw => (hd w (Metric.ball_subset_closedBall hw)).differentiableWithinAt, ?_⟩
    intro w hw
    exact (hd w ((closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
      hw)).continuousAt.continuousWithinAt
  have hM (w : ℂ) (hw : w ∈ Metric.sphere (0 : ℂ) r) :
      ‖mobiusDiskKernel x w‖ ≤ Real.exp (x * (r / (1 + r))) := by
    apply mobius_kernel_norm_le hx hr.le hr1
    simpa only [dist_zero_right] using (Metric.mem_sphere.mp hw).le
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hc hM
  rw [mobiusDiskCoeff, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  convert h using 1 <;> ring
```
