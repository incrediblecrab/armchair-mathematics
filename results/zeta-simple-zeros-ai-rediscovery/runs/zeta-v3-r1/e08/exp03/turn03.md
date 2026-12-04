```lean
namespace GrowingDisk

noncomputable section

def X (s : ℂ) : ℂ := 1 + s * (s - 1) * completedRiemannZeta₀ s

theorem analyticAt_X (s : ℂ) : AnalyticAt ℂ X s := by
  apply Differentiable.analyticAt
  unfold X
  have hd := differentiable_completedZeta₀
  fun_prop

theorem X_eq_completed {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    X s = s * (s - 1) * completedRiemannZeta s := by
  rw [X, completedRiemannZeta_eq]
  have h : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp [h0, h] <;> ring

theorem X_eq_zeta {s : ℂ} (hp : 0 < s.re) (h1 : s ≠ 1) :
    X s = (s * (s - 1) * s.Gammaℝ) * riemannZeta s := by
  have h0 : s ≠ 0 := by
    rintro rfl
    simpa using hp
  have hG : s.Gammaℝ ≠ 0 := by exact?
  rw [X_eq_completed h0 h1, riemannZeta_def_of_ne_zero h0]
  field_simp [hG]

theorem X_two_ne : X 2 ≠ 0 := by
  have hp : 0 < (2 : ℂ).re := by change (0 : ℝ) < 2; norm_num
  have h1 : (2 : ℂ) ≠ 1 := by norm_num
  have hG : (2 : ℂ).Gammaℝ ≠ 0 := by exact?
  have hζ : riemannZeta 2 ≠ 0 := by
    first
    | exact riemannZeta_ne_zero_of_one_le_re (by change (1 : ℝ) ≤ 2; norm_num)
    | exact riemannZeta_ne_zero_of_one_lt_re (by change (1 : ℝ) < 2; norm_num)
    | exact?
  rw [X_eq_zeta hp h1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h1)) hG) hζ

theorem norm_X_le_of_theta_bound {s : ℂ} {R : ℕ} (hs : ‖s-2‖ ≤ 2*(R : ℝ))
    (hθ : ‖completedRiemannZeta₀ s‖ ≤ 4*(R.factorial : ℝ)) :
    ‖X s‖ ≤ 1 + 4*(2*(R : ℝ)+2)*(2*(R : ℝ)+1)*(R.factorial : ℝ) := by
  have h₁ : ‖s‖ ≤ 2*(R : ℝ)+2 := calc
    ‖s‖ = ‖(s-2)+2‖ := by rw [sub_add_cancel]
    _ ≤ ‖s-2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by simpa using add_le_add_right hs 2
  have h₂ : ‖s-1‖ ≤ 2*(R : ℝ)+1 := calc
    ‖s-1‖ = ‖(s-2)+1‖ := by congr 1; ring
    _ ≤ ‖s-2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by simpa using add_le_add_right hs 1
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖s * (s - 1) * completedRiemannZeta₀ s‖ := norm_add_le _ _
    _ = 1 + (‖s‖ * ‖s-1‖) * ‖completedRiemannZeta₀ s‖ := by simp only [norm_one, norm_mul]
    _ ≤ 1 + ((2*(R : ℝ)+2)*(2*(R : ℝ)+1))*(4*(R.factorial : ℝ)) := by gcongr
    _ = _ := by ring

set_option pp.fieldNotation false in
example (s : ℂ) : completedRiemannZeta₀ s = completedRiemannZeta₀ s := by
  unfold completedRiemannZeta₀ HurwitzZeta.completedHurwitzZetaEven₀
  trace_state
  first | unfold WeakFEPair.Λ₀ | unfold StrongFEPair.Λ₀ | skip
  trace_state
  dsimp only [HurwitzZeta.hurwitzEvenFEPair]
  trace_state
  rfl

#check analyticOrderAt_congr
#check analyticOrderAt_mul
#check AnalyticAt.analyticOrderAt_mul
#check analyticOrderAt_eq_zero
#check MeromorphicOn.divisor_apply
#check MeromorphicOn.divisor_nonneg
#check AnalyticAt.meromorphicOrderAt_eq
#check Real.circleAverage_mono
#check Real.circleAverage_le_of_le
#check finsum_le_finsum
#check Complex.norm_le_abs_re_add_abs_im
#check HurwitzZeta.hurwitzEvenFEPair

end
end GrowingDisk
```
