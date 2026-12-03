```lean
noncomputable def pairToyH (z : ℂ) : ℂ :=
  (z ^ 2 + 1 / 400) * ((z + 2) ^ 2 + 1 / 400)

noncomputable def pairToyQ (z : ℂ) : ℂ := 4 * (z ^ 2 + 1 / 400)

noncomputable def pairToyRoot : ℂ := ((1 / 20 : ℝ) : ℂ) * Complex.I

theorem pairToy_error {z : ℂ} (hz : ‖z‖ ≤ 1 / 10) :
    ‖pairToyH z - pairToyQ z‖ ≤ 33 / 6400 := by
  have hsq : ‖z‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hz 2
  have h₁ : ‖z ^ 2 + (1 / 400 : ℂ)‖ ≤ 1 / 80 := calc
    _ ≤ ‖z ^ 2‖ + ‖(1 / 400 : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_pow]; norm_num [norm_div] at * <;> linarith
  have h₂ : ‖4 * z + (z ^ 2 + (1 / 400 : ℂ))‖ ≤ 33 / 80 := calc
    _ ≤ ‖(4 : ℂ) * z‖ + ‖z ^ 2 + (1 / 400 : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_mul]; norm_num at * <;> linarith
  have he : pairToyH z - pairToyQ z =
      (z ^ 2 + 1 / 400) * (4 * z + (z ^ 2 + 1 / 400)) := by
    unfold pairToyH pairToyQ
    ring
  rw [he, norm_mul]
  calc
    _ ≤ (1 / 80 : ℝ) * (33 / 80) :=
      mul_le_mul h₁ h₂ (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num

theorem pairToy_circle {z : ℂ} (hz : ‖z‖ = 1 / 10) :
    3 / 100 ≤ ‖pairToyQ z‖ := by
  have h := norm_sub_le (z ^ 2 + (1 / 400 : ℂ)) (1 / 400)
  rw [add_sub_cancel_right, norm_pow, hz] at h
  norm_num [norm_div] at h
  rw [pairToyQ, norm_mul]
  norm_num <;> linarith

theorem pairToy_diameter {z : ℂ} (hz : z.im = 0) :
    1 / 100 ≤ ‖pairToyQ z‖ := by
  have he : z ^ 2 + 1 / 400 = ((z.re ^ 2 + 1 / 400 : ℝ) : ℂ) := by
    have hr : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hz)
    push_cast
    rw [← hr]
  rw [pairToyQ, norm_mul, he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  norm_num <;> nlinarith only [sq_nonneg z.re]

theorem pairToyRoot_sq : pairToyRoot ^ 2 = -(1 / 400 : ℂ) := by
  norm_num [pairToyRoot, mul_pow, Complex.I_sq, div_pow]

theorem pairToyRoot_norm : ‖pairToyRoot‖ = 1 / 20 := by
  rw [pairToyRoot, norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]
  norm_num

theorem pairToy_factor (w : ℂ) :
    w ^ 2 + 1 / 400 = (w - pairToyRoot) * (w - -pairToyRoot) := by
  linear_combination pairToyRoot_sq

theorem pairToy_shift_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1 / 10) :
    (z + 2) ^ 2 + 1 / 400 ≠ 0 := by
  have hre : pairToyRoot.re = 0 := by norm_num [pairToyRoot, Complex.mul_re]
  have htwo : (2 : ℂ).re = 2 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.add_re, Complex.one_re] <;> norm_num
  have hx := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1
  rw [pairToy_factor, Ne, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rintro (he | he)
  · have h := congrArg Complex.re he
    simp only [Complex.add_re, htwo, hre] at h
    linarith
  · have h := congrArg Complex.re he
    simp only [Complex.add_re, htwo, Complex.neg_re, hre] at h
    linarith

theorem pairToy_disk_roots {z : ℂ} (hz : ‖z‖ ≤ 1 / 10) :
    pairToyH z = 0 ↔ z = pairToyRoot ∨ z = -pairToyRoot := by
  rw [pairToyH, mul_eq_zero, or_iff_left (pairToy_shift_ne_zero hz), pairToy_factor,
    mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem pairToy_disk_simple {z : ℂ} (hz : ‖z‖ ≤ 1 / 10) (he : pairToyH z = 0) :
    deriv pairToyH z ≠ 0 := by
  have hs := pairToy_shift_ne_zero hz
  have hzero : z ^ 2 + 1 / 400 = 0 := (mul_eq_zero.mp he).resolve_right hs
  have hn : z ≠ 0 := by
    rintro rfl
    norm_num at hzero
  let g : ℂ → ℂ := fun w => (w + z) * ((w + 2) ^ 2 + 1 / 400)
  have heq : pairToyH = ((fun w : ℂ => w - z) * g) := by
    funext w
    change (w ^ 2 + 1 / 400) * ((w + 2) ^ 2 + 1 / 400) =
      (w - z) * ((w + z) * ((w + 2) ^ 2 + 1 / 400))
    linear_combination ((w + 2) ^ 2 + 1 / 400) * hzero
  have hdg : DifferentiableAt ℂ g z := by
    dsimp [g]
    fun_prop
  have hd := ((hasDerivAt_id z).sub_const z).mul hdg.hasDerivAt
  have hh : deriv pairToyH z = g z := by
    rw [heq]
    simpa using hd.deriv
  rw [hh]
  have hzz : z + z ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero (by norm_num) hn
  exact mul_ne_zero hzz hs

theorem pairToy_moment_test :
    2 * (pairToyRoot ^ 2 + (-pairToyRoot) ^ 2) -
      (pairToyRoot + -pairToyRoot) ^ 2 = -(1 / 100 : ℂ) := by
  linear_combination 4 * pairToyRoot_sq
```
