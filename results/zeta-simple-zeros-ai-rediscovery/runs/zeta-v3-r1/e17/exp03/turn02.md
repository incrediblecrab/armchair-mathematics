```lean
namespace GaussianHeight

open Complex Set MeasureTheory

noncomputable section

def point (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

def window (u H ν : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(((z - (u : ℂ)) * ((H⁻¹ : ℝ) : ℂ)) ^ 2) + z * I * (ν : ℂ))

theorem norm_window (u H ν x y : ℝ) :
    ‖window u H ν (point x y)‖ =
      Real.exp ((y/H)^2 - ((x-u)/H)^2 - y*ν) := by
  rw [window, Complex.norm_exp]
  congr 1
  simp [point, pow_two, div_eq_mul_inv, Complex.mul_re, Complex.mul_im,
    Complex.sub_re, Complex.sub_im] <;> ring

theorem window_majorant (u ν x : ℝ) {H y : ℝ} (hH : 0 < H) (hy : |y| ≤ H) :
    ‖window u H ν (point x y)‖ ≤
      Real.exp (1 - ((x-u)/H)^2 - y*ν) := by
  rw [norm_window]
  apply Real.exp_le_exp.mpr
  have h : |y/H| ≤ 1 := by
    rw [abs_div, abs_of_pos hH]
    exact (div_le_one hH).mpr hy
  nlinarith only [mul_self_le_mul_self (abs_nonneg (y/H)) h, sq_abs (y/H)]

private theorem edge_norm {f : ℝ → ℂ} {a b C : ℝ}
    (hf : ∀ x ∈ uIcc a b, ‖f x‖ ≤ C) :
    ‖∫ x in a..b, f x‖ ≤ C * |b-a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  apply hf
  first | exact hx | exact uIoc_subset_uIcc hx | exact ⟨hx.1.le, hx.2⟩

theorem rectangle_shift (f : ℂ → ℂ) (a b d C : ℝ)
    (hhol : DifferentiableOn ℂ f (uIcc a b ×ℂ uIcc 0 d))
    (hl : ∀ y ∈ uIcc 0 d, ‖f (point a y)‖ ≤ C)
    (hr : ∀ y ∈ uIcc 0 d, ‖f (point b y)‖ ≤ C) :
    ‖∫ x in a..b, f (point x 0)‖ ≤
      ‖∫ x in a..b, f (point x d)‖ + 2*C*|d| := by
  let B := ∫ x in a..b, f (point x 0)
  let U := ∫ x in a..b, f (point x d)
  let L := ∫ y in (0 : ℝ)..d, f (point a y)
  let R := ∫ y in (0 : ℝ)..d, f (point b y)
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    f (⟨a, 0⟩ : ℂ) (⟨b, d⟩ : ℂ) hhol
  change ((B - U) + I • R) - I • L = 0 at he
  have hid : B = (U - I • R) + I • L := by linear_combination he
  have hL : ‖L‖ ≤ C * |d| := by simpa [L] using edge_norm hl
  have hR : ‖R‖ ≤ C * |d| := by simpa [R] using edge_norm hr
  change ‖B‖ ≤ ‖U‖ + 2*C*|d|
  calc
    ‖B‖ = ‖(U - I • R) + I • L‖ := congrArg (fun z : ℂ => ‖z‖) hid
    _ ≤ ‖U - I • R‖ + ‖I • L‖ := norm_add_le _ _
    _ ≤ (‖U‖ + ‖I • R‖) + ‖I • L‖ := add_le_add_left (norm_sub_le _ _) _
    _ ≤ _ := by
      simp only [norm_smul, Complex.norm_I, one_mul]
      linarith only [hL, hR]

end
end GaussianHeight

#check intervalIntegral.integral_mono_on
#check Real.hasDerivAt_arctan
#check Real.add_one_le_exp
```
