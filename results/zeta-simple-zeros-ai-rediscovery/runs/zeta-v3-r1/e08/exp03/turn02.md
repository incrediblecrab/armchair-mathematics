```lean
namespace GrowingDisk

open MeasureTheory
noncomputable section

def psi (x : ℝ) : ℝ := ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1)^2 * x)

theorem psi_nonneg (x : ℝ) : 0 ≤ psi x :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

theorem psi_le {x : ℝ} (hx : 1 ≤ x) : psi x ≤ 2 * Real.exp (-x) := by
  let q := Real.exp (-x)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hhalf : q ≤ 1 / 2 := by
    dsimp [q]
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp x])
  have hlt : q < 1 := by linarith
  have hterm (n : ℕ) :
      Real.exp (-Real.pi * ((n : ℝ) + 1)^2 * x) ≤ q * q^n := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have ha : (n : ℝ) + 1 ≤ Real.pi * ((n : ℝ) + 1)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ Real.pi - 1 by linarith [Real.pi_gt_three])
        (sq_nonneg ((n : ℝ) + 1)), sq_nonneg (n : ℝ), hn]
    calc
      _ ≤ Real.exp (-x + (n : ℝ) * (-x)) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ x)]
      _ = _ := by rw [Real.exp_add, Real.exp_nat_mul]
  have hs : Summable (fun n : ℕ => q * q^n) :=
    (summable_geometric_of_lt_one hq hlt).mul_left q
  have hf := Summable.of_nonneg_of_le (fun n : ℕ => (Real.exp_pos _).le) hterm hs
  calc
    psi x ≤ ∑' n : ℕ, q * q^n := hf.tsum_le_tsum hterm hs
    _ = q * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq hlt]
    _ ≤ 2 * q := by
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ (by linarith : 0 < 1 - q)).mpr
      nlinarith only [mul_nonneg hq (sub_nonneg.mpr hhalf)]

theorem disk_exponents {s : ℂ} {R : ℕ} (hs : ‖s - 2‖ ≤ 2 * (R : ℝ)) :
    s.re / 2 - 1 ≤ R ∧ (1 - s.re) / 2 - 1 ≤ R := by
  have hp := abs_le.mp ((Complex.abs_re_le_norm (s - 2)).trans hs)
  rw [Complex.sub_re, show (2 : ℂ).re = 2 from rfl] at hp
  constructor <;> linarith [hp.1, hp.2]

def kernel (s : ℂ) (x : ℝ) : ℂ :=
  (psi x : ℂ) * ((x : ℂ) ^ (s/2) + (x : ℂ) ^ ((1-s)/2)) / (x : ℂ)

theorem norm_kernel_le {s : ℂ} {R : ℕ} (hs : ‖s-2‖ ≤ 2*(R : ℝ))
    {x : ℝ} (hx : 1 ≤ x) : ‖kernel s x‖ ≤ 4 * (Real.exp (-x) * x^R) := by
  have hx0 : 0 < x := by linarith
  have hd := disk_exponents hs
  have hdiv (a : ℂ) : (a/2).re = a.re/2 := by
    norm_num [Complex.div_re, Complex.normSq_apply] <;> ring
  have hpow (z : ℂ) (hz : z.re ≤ (R : ℝ) + 1) : ‖(x : ℂ)^z‖ ≤ x^R*x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    calc
      _ ≤ x ^ ((R : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hx hz
      _ = _ := by rw [Real.rpow_add hx0, Real.rpow_natCast, Real.rpow_one]
  have h₁ := hpow (s/2) (by rw [hdiv]; linarith [hd.1])
  have h₂ := hpow ((1-s)/2) (by rw [hdiv, Complex.sub_re, Complex.one_re]; linarith [hd.2])
  have hsum := (norm_add_le ((x : ℂ) ^ (s/2)) ((x : ℂ) ^ ((1-s)/2))).trans
    (add_le_add h₁ h₂)
  have hnψ : ‖(psi x : ℂ)‖ = psi x := by simp [Real.norm_eq_abs, abs_of_nonneg (psi_nonneg x)]
  have hnx : ‖(x : ℂ)‖ = x := by simp [Real.norm_eq_abs, abs_of_pos hx0]
  rw [kernel, norm_div, norm_mul, hnψ, hnx]
  apply (div_le_iff₀ hx0).mpr
  calc
    _ ≤ (2 * Real.exp (-x)) * (x^R*x + x^R*x) :=
      mul_le_mul (psi_le hx) hsum (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem norm_thetaIntegral_le {s : ℂ} {R : ℕ} (hs : ‖s-2‖ ≤ 2*(R : ℝ)) :
    ‖∫ x in Ioi (1 : ℝ), kernel s x‖ ≤ 4 * (R.factorial : ℝ) := by
  have hgamma : (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x^R) = (R.factorial : ℝ) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      ((Real.Gamma_eq_integral (s := (R : ℝ)+1) (by positivity)).symm.trans
        (Real.Gamma_nat_eq_factorial R))
  have hi : IntegrableOn (fun x : ℝ => Real.exp (-x) * x^R) (Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at hgamma
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero R)) hgamma.symm
  have hsub : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi (by norm_num)
  calc
    _ ≤ ∫ x in Ioi (1 : ℝ), 4 * (Real.exp (-x) * x^R) := by
      apply norm_integral_le_of_norm_le ((hi.mono_set hsub).const_mul (4 : ℝ))
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      exact norm_kernel_le hs (le_of_lt hx)
    _ ≤ ∫ x in Ioi (0 : ℝ), 4 * (Real.exp (-x) * x^R) := by
      apply setIntegral_mono_set (hi.const_mul (4 : ℝ))
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
        have hx0 : 0 < x := hx
        positivity
      · exact Filter.Eventually.of_forall (fun _ hx => hsub hx)
    _ = _ := by rw [integral_const_mul, hgamma]

example (s : ℂ) : completedRiemannZeta₀ s = completedRiemannZeta₀ s := by
  unfold completedRiemannZeta₀
  trace_state
  try unfold HurwitzZeta.completedHurwitzZetaEven₀
  trace_state
  rfl

example : Differentiable ℂ completedRiemannZeta₀ := by exact?

end
end GrowingDisk
```
