```lean
namespace BandTriangle

open MeasureTheory Real

noncomputable section

-- Twice sin²(qt/2)/t². Its value at the single point t = 0 is immaterial.
def kernel (q t : ℝ) : ℝ := (1 - cos (q*t)) / t^2

theorem kernel_integrable (q : ℝ) : Integrable (kernel q) := by
  have hi : Integrable (fun t : ℝ => (1+t^2)⁻¹) := by
    first | exact integrable_inv_one_add_sq | exact?
  apply (hi.const_mul (q^2+2)).mono' (by unfold kernel; fun_prop)
  apply Filter.Eventually.of_forall
  intro t
  change ‖(1 - cos (q*t)) / t^2‖ ≤ (q^2+2) * (1+t^2)⁻¹
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg _))]
  by_cases ht : t = 0
  · subst t
    simp <;> positivity
  rw [← div_eq_mul_inv, div_le_div_iff₀ (sq_pos_of_ne_zero ht) (by positivity)]
  have hs : |sin (q*t/2)| ≤ |q*t/2| := by
    first | exact Real.abs_sin_le_abs _ | exact?
  have hsq : sin (q*t/2)^2 ≤ (q*t/2)^2 := by
    simpa only [← sq, sq_abs] using mul_self_le_mul_self (abs_nonneg _) hs
  have hc := cos_two_mul (q*t/2)
  rw [show 2*(q*t/2) = q*t by ring] at hc
  have hsmall : 1 - cos (q*t) ≤ q^2*t^2 := by
    nlinarith only [hsq, hc, sin_sq_add_cos_sq (q*t/2), sq_nonneg (q*t)]
  have hlarge : 1 - cos (q*t) ≤ 2 := by linarith [neg_one_le_cos (q*t)]
  nlinarith only [hsmall, mul_le_mul_of_nonneg_right hlarge (sq_nonneg t)]

theorem kernel_mass (a : ℝ) :
    (∫ t : ℝ, kernel a t) = |a| * ∫ t : ℝ, kernel 1 t := by
  by_cases ha : a = 0
  · simp [ha, kernel]
  have hf : kernel a = fun t => a^2 * kernel 1 (a*t) := by
    funext t
    simp only [kernel, one_mul, mul_pow, div_eq_mul_inv, mul_inv_rev]
    field_simp [ha] <;> ring
  have hscale : (∫ t : ℝ, kernel 1 (a*t)) = |a⁻¹| • ∫ t : ℝ, kernel 1 t := by
    first
    | exact Measure.integral_comp_mul_left _ _
    | exact integral_comp_mul_left _ _
    | exact?
  rw [hf, integral_const_mul, hscale, smul_eq_mul, abs_inv, ← sq_abs a]
  field_simp [abs_ne_zero.mpr ha] <;> ring

theorem cos_transform (q d : ℝ) :
    (∫ t : ℝ, kernel q t * cos (d*t)) =
      (|d+q| + |d-q| - 2*|d|)/2 * ∫ t : ℝ, kernel 1 t := by
  calc
    _ = ∫ t : ℝ, (1/2 : ℝ) * ((kernel (d+q) t + kernel (d-q) t) - 2*kernel d t) := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      simp only [kernel, add_mul, sub_mul, cos_add, cos_sub, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [integral_const_mul,
        integral_sub ((kernel_integrable _).add (kernel_integrable _))
          ((kernel_integrable _).const_mul 2),
        integral_add (kernel_integrable _) (kernel_integrable _), integral_const_mul,
        kernel_mass (d+q), kernel_mass (d-q), kernel_mass d]
      ring

theorem cos_transform_zero {q d : ℝ} (hq : 0 ≤ q) (hd : q ≤ |d|) :
    (∫ t : ℝ, kernel q t * cos (d*t)) = 0 := by
  rw [cos_transform]
  rcases le_or_gt 0 d with hp | hn
  · rw [abs_of_nonneg hp] at hd
    rw [abs_of_nonneg (by linarith : 0 ≤ d+q), abs_of_nonneg (by linarith : 0 ≤ d-q),
      abs_of_nonneg hp]
    ring
  · rw [abs_of_neg hn] at hd
    rw [abs_of_nonpos (by linarith : d+q ≤ 0), abs_of_nonpos (by linarith : d-q ≤ 0),
      abs_of_neg hn]
    ring

end
end BandTriangle

#check MeasureTheory.integral_neg_eq_self
#check MeasureTheory.integral_complex_ofReal
#check MeasureTheory.integral_re
#check MeasureTheory.integral_im
#check Complex.exp_mul_I
#check Complex.normSq_eq_conj_mul_self
#check Complex.sq_norm
#check MeasureTheory.Integrable.bdd_mul
#check MeasureTheory.Integrable.mul_bdd
```
