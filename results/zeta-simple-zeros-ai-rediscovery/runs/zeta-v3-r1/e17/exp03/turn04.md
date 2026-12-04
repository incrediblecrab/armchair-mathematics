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
  simp only [div_eq_mul_inv]
  generalize H⁻¹ = j
  simp [point, pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;> ring

private theorem sq_div_le {y H : ℝ} (hH : 0 < H) (hy : |y| ≤ H) :
    (y/H)^2 ≤ 1 := by
  have h : |y/H| ≤ 1 := by
    rw [abs_div, abs_of_pos hH]
    exact (div_le_one hH).mpr hy
  nlinarith only [mul_self_le_mul_self (abs_nonneg (y/H)) h, sq_abs (y/H)]

private theorem edge_norm {f : ℝ → ℂ} {a b C : ℝ}
    (hf : ∀ x ∈ uIcc a b, ‖f x‖ ≤ C) :
    ‖∫ x in a..b, f x‖ ≤ C * |b-a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  exact hf x (uIoc_subset_uIcc hx)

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

private theorem gaussian_mass {a b u H : ℝ} (hab : a ≤ b) (hH : 0 < H) :
    (∫ x in a..b, Real.exp (-(((x-u)/H)^2))) ≤ H * Real.pi := by
  let v := fun x : ℝ => (x-u)/H
  let g := fun x : ℝ => 1/(1+(v x)^2)
  have hden : Continuous (fun x : ℝ => 1+(v x)^2) := by dsimp [v]; fun_prop
  have hc : Continuous g := continuous_const.div hden
    (fun x => (show (0 : ℝ) < 1+(v x)^2 by positivity).ne')
  have he : Continuous (fun x : ℝ => Real.exp (-(v x)^2)) := by dsimp [v]; fun_prop
  have hd (x : ℝ) : HasDerivAt (fun t => H * Real.arctan (v t)) (g x) x := by
    have hv : HasDerivAt v (1/H) x := ((hasDerivAt_id x).sub_const u).div_const H
    convert ((Real.hasDerivAt_arctan (v x)).comp x hv).const_mul H using 1 <;>
      first | rfl | (dsimp only [g]; field_simp [hH.ne'] <;> ring)
  calc
    _ ≤ ∫ x in a..b, g x := by
      apply intervalIntegral.integral_mono_on hab (he.intervalIntegrable a b)
        (hc.intervalIntegrable a b)
      intro x _
      change Real.exp (-(v x)^2) ≤ 1/(1+(v x)^2)
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith only [Real.add_one_le_exp ((v x)^2)])
    _ = H * Real.arctan (v b) - H * Real.arctan (v a) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable a b)
    _ = H * (Real.arctan (v b) - Real.arctan (v a)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      linarith only [Real.arctan_lt_pi_div_two (v b), Real.neg_pi_div_two_lt_arctan (v a)]) hH.le

theorem gaussian_rectangle {a b u D H ν M : ℝ} (A : ℂ → ℂ)
    (hab : a ≤ b) (hH : 0 < H) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (ha : D ≤ |a-u|) (hb : D ≤ |b-u|)
    (hhol : ∀ z : ℂ, z.re ∈ uIcc a b → |z.im| ≤ H → DifferentiableAt ℂ A z)
    (hbd : ∀ z : ℂ, z.re ∈ uIcc a b → |z.im| ≤ H → ‖A z‖ ≤ M) :
    ‖∫ x in a..b, A (point x 0) * window u H ν (point x 0)‖ ≤
      M * Real.exp (1-H*|ν|) * (H*Real.pi) +
      2 * (M * Real.exp (1-(D/H)^2)) * H := by
  let d : ℝ := if 0 ≤ ν then H else -H
  have hd : |d| = H := by by_cases h : 0 ≤ ν <;> simp [d, h, abs_of_pos hH]
  have hphase : d*ν = H*|ν| := by
    by_cases h : 0 ≤ ν
    · simp [d, h, abs_of_nonneg h]
    · simp [d, h, abs_of_neg (lt_of_not_ge h)]
  have hyr {y : ℝ} (hy : y ∈ uIcc 0 d) : |y| ≤ H ∧ 0 ≤ y*ν := by
    by_cases h : 0 ≤ ν
    · rw [show d = H from if_pos h, uIcc_of_le hH.le] at hy
      exact ⟨by simpa only [abs_of_nonneg hy.1] using hy.2, mul_nonneg hy.1 h⟩
    · rw [show d = -H from if_neg h, uIcc_of_ge (neg_nonpos.mpr hH.le)] at hy
      exact ⟨by rw [abs_of_nonpos hy.2]; linarith only [hy.1],
        mul_nonneg_of_nonpos_of_nonpos hy.2 (le_of_not_ge h)⟩
  let f := fun z : ℂ => A z * window u H ν z
  have hf {z : ℂ} (hx : z.re ∈ uIcc a b) (hy : |z.im| ≤ H) :
      DifferentiableAt ℂ f z := by
    apply (hhol z hx hy).mul
    unfold window
    fun_prop
  have hpt {x y : ℝ} (hx : x ∈ uIcc a b) (hy : |y| ≤ H) :
      ‖f (point x y)‖ ≤ M * Real.exp (1 - ((x-u)/H)^2 - y*ν) := by
    dsimp only [f]
    rw [norm_mul, norm_window]
    apply mul_le_mul (hbd _ (by simpa [point] using hx) (by simpa [point] using hy))
      (Real.exp_le_exp.mpr (by linarith only [sq_div_le hH hy])) (Real.exp_pos _).le hM
  have hv {x : ℝ} (hx : x ∈ uIcc a b) (hDx : D ≤ |x-u|) (y : ℝ) (hy : y ∈ uIcc 0 d) :
      ‖f (point x y)‖ ≤ M * Real.exp (1-(D/H)^2) := by
    have hs : D/H ≤ |(x-u)/H| := by
      rw [abs_div, abs_of_pos hH]
      exact div_le_div_of_nonneg_right hDx hH.le
    apply (hpt hx (hyr hy).1).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
    nlinarith only [(hyr hy).2, sq_abs ((x-u)/H),
      mul_self_le_mul_self (div_nonneg hD hH.le) hs]
  have hr := rectangle_shift f a b d (M * Real.exp (1-(D/H)^2))
    (fun z hz => (hf hz.1 (hyr hz.2).1).differentiableWithinAt)
    (hv left_mem_uIcc ha) (hv right_mem_uIcc hb)
  rw [hd] at hr
  refine hr.trans (add_le_add_left ?_ _)
  let P := M * Real.exp (1-H*|ν|)
  have hcpt : Continuous (fun x : ℝ => point x d) := by unfold point; fun_prop
  have hc : ContinuousOn (fun x : ℝ => f (point x d)) (uIcc a b) := by
    intro x hx
    have h := hf (z := point x d) (by simpa [point] using hx) (by simpa [point] using hd.le)
    exact (h.continuousAt.comp hcpt.continuousAt).continuousWithinAt
  have hg : Continuous (fun x : ℝ => Real.exp (-(((x-u)/H)^2))) := by fun_prop
  calc
    _ ≤ ∫ x in a..b, ‖f (point x d)‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ x in a..b, P * Real.exp (-(((x-u)/H)^2)) := by
      apply intervalIntegral.integral_mono_on hab hc.norm.intervalIntegrable
        ((continuous_const.mul hg).intervalIntegrable a b)
      intro x hx
      rw [← uIcc_of_le hab] at hx
      apply (hpt hx hd.le).trans
      have hs : 1 - ((x-u)/H)^2 - d*ν = (1-H*|ν|) + -(((x-u)/H)^2) := by
        rw [hphase]; ring
      rw [hs, Real.exp_add]
      exact le_of_eq (mul_assoc _ _ _).symm
    _ = P * (∫ x in a..b, Real.exp (-(((x-u)/H)^2))) := by
      rw [intervalIntegral.integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_mass hab hH) (mul_nonneg hM (Real.exp_pos _).le)

def gammaPairRatio (p q v : ℂ) : ℂ :=
  (Complex.Gamma (p+v) * Complex.Gamma (q+v)) / (Complex.Gamma p * Complex.Gamma q)

theorem group_dual (p q δ w : ℂ)
    (hmid : Complex.Gamma (p+δ) * Complex.Gamma (q+δ) ≠ 0) :
    gammaPairRatio p q δ * gammaPairRatio (p+δ) (q+δ) w =
      gammaPairRatio p q (δ+w) := by
  have cancel (A B C : ℂ) (hB : B ≠ 0) : B/A * (C/B) = C/A := by
    calc
      _ = (B/B) * (C/A) := by ring
      _ = _ := by rw [div_self hB, one_mul]
  unfold gammaPairRatio
  rw [← add_assoc p δ w, ← add_assoc q δ w]
  exact cancel _ _ _ hmid

end
end GaussianHeight
```
