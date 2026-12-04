```lean
namespace GrowingDisk

def psi (x : ℝ) : ℝ := ∑' n : ℕ, Real.exp (-Real.pi * ((n : ℝ) + 1)^2 * x)

theorem psi_nonneg (x : ℝ) : 0 ≤ psi x :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

theorem psi_le {x : ℝ} (hx : 1 ≤ x) : psi x ≤ 2 * Real.exp (-x) := by
  let q := Real.exp (-x)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hhalf : q ≤ 1 / 2 := by
    dsimp [q]
    rw [Real.exp_neg]
    have he := Real.add_one_le_exp x
    have hex := Real.exp_pos x
    apply (inv_le_comm₀ hex (by norm_num : (0 : ℝ) < 2)).mpr
    linarith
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
  have h := (Complex.abs_re_le_norm (s - 2)).trans hs
  have hp := abs_le.mp h
  simp only [Complex.sub_re, Complex.ofNat_re] at hp
  constructor <;> linarith [hp.1, hp.2]

end GrowingDisk

#check Complex.norm_cpow_eq_rpow_re_of_pos
#check Real.Gamma_eq_integral
#check Real.Gamma_nat_eq_factorial
#check MeasureTheory.integral_mono_set
#check MeasureTheory.norm_integral_le_of_norm_le
#check completedRiemannZeta
#check completedRiemannZeta₀
#check completedHurwitzZetaEven₀
#check completedRiemannZeta_eq
#check riemannZeta_def_of_ne_zero
#check AnalyticOnNhd.circleAverage_log_norm
#check MeromorphicOn.circleAverage_log_norm
```
