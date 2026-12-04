```lean
namespace ShiftedZetaBox

open Complex MeasureTheory GaussianHeight

noncomputable section

def X (s : ℂ) : ℂ := 1 + s * (s - 1) * completedRiemannZeta₀ s

def B (a b w : ℂ) : ℂ := Complex.exp (w ^ 2) * X (a + w) * X (b + w)

private theorem X_reflect (s : ℂ) : X (1 - s) = X s := by
  have h : completedRiemannZeta₀ (1 - s) = completedRiemannZeta₀ s := by
    first | exact completedRiemannZeta₀_one_sub s | exact?
  unfold X
  rw [h]
  ring

private theorem B_neg (a b w : ℂ) : B a b (-w) = B (1-a) (1-b) w := by
  simp only [B, show (-w)^2 = w^2 by ring,
    show 1-a+w = 1-(a + -w) by ring, show 1-b+w = 1-(b + -w) by ring,
    X_reflect]

private theorem B_diff (a b : ℂ) : Differentiable ℂ (B a b) := by
  have h : Differentiable ℂ completedRiemannZeta₀ := by
    first | exact differentiable_completedZeta₀ | exact?
  unfold B X
  fun_prop

private theorem point_ne {s : ℝ} (hs : 0 < s) (t : ℝ) : point s t ≠ 0 := by
  intro e
  exact hs.ne' (by simpa [point] using congrArg Complex.re e)

private theorem inverse_pair {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (point s t)⁻¹ + (point s (-t))⁻¹ = ((2*s/(s^2+t^2) : ℝ) : ℂ) := by
  have hp : point s t * point s (-t) = (s : ℂ)^2 + (t : ℂ)^2 := by
    calc
      _ = (s : ℂ)^2 - (t : ℂ)^2 * I^2 := by
        simp only [point, Complex.ofReal_neg]
        ring
      _ = _ := by rw [Complex.I_sq]; ring
  push_cast
  rw [← hp]
  field_simp [point_ne hs t, point_ne hs (-t)] <;> simp [point] <;> ring

private theorem poisson_segment {s : ℝ} (hs : 0 < s) (U : ℝ) :
    (∫ t in -U..U, ((2*s/(s^2+t^2) : ℝ) : ℂ)) =
      ((4 * Real.arctan (U/s) : ℝ) : ℂ) := by
  have hd (t : ℝ) : HasDerivAt (fun v : ℝ => 2 * Real.arctan (v/s))
      (2*s/(s^2+t^2)) t := by
    have hv : HasDerivAt (fun v : ℝ => v/s) (1/s) t := (hasDerivAt_id t).div_const s
    convert ((Real.hasDerivAt_arctan (t/s)).comp t hv).const_mul (2 : ℝ) using 1 <;>
      first | rfl | (dsimp; field_simp [hs.ne', (by positivity : s^2+t^2 ≠ 0),
        (by positivity : 1+(t/s)^2 ≠ 0)] <;> ring)
  have hc (t : ℝ) : HasDerivAt (fun v : ℝ => ((2 * Real.arctan (v/s) : ℝ) : ℂ))
      ((2*s/(s^2+t^2) : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd t)
  have hi : Continuous (fun t : ℝ => ((2*s/(s^2+t^2) : ℝ) : ℂ)) := by
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hc t)
    (hi.intervalIntegrable _ _), neg_div, Real.arctan_neg]
  push_cast
  ring

/-- Finite-height direct-plus-dual contour identity for the pole-cleared completed
zeta product. The horizontal errors are integrals of the pole-subtracted kernel;
the corresponding main-term coefficient tends to `2 * π` as `U / σ → ∞`. -/
theorem finite_shifted_identity (a b : ℂ) {σ U : ℝ} (hσ : 0 < σ) (hU : 0 < U) :
    (∫ t in -U..U, B a b (point σ t) / point σ t) +
      (∫ t in -U..U, B (1-a) (1-b) (point σ t) / point σ t) =
    ((4 * Real.arctan (U/σ) : ℝ) : ℂ) * (X a * X b) +
      I * ((∫ x in -σ..σ, (B a b (point x (-U)) - X a * X b) / point x (-U)) -
           (∫ x in -σ..σ, (B a b (point x U) - X a * X b) / point x U)) := by
  let c := X a * X b
  let g := dslope (B a b) 0
  have hB := B_diff a b
  have hg : Differentiable ℂ g := by
    dsimp only [g]
    first | exact hB.dslope _ | exact hB.dslope | exact?
  have h0 : B a b 0 = c := by simp [B, c]
  have hgval {z : ℂ} (hz : z ≠ 0) : g z = (B a b z - c)/z := by
    change dslope (B a b) 0 z = _
    first
    | rw [dslope_of_ne hz, slope_def_module, sub_zero, smul_eq_mul, h0, div_eq_mul_inv,
        mul_comm]
    | simp [dslope, slope, hz, h0, div_eq_mul_inv, mul_comm]
  let side := fun y : ℝ => ∫ x in -σ..σ, (B a b (point x y) - c) / point x y
  have hedge (y : ℝ) (hy : y ≠ 0) :
      (∫ x in -σ..σ, g (point x y)) = side y := by
    apply intervalIntegral.integral_congr
    intro x _
    exact hgval (fun e => hy (by simpa [point] using congrArg Complex.im e))
  let R := ∫ t in -U..U, g (point σ t)
  let L := ∫ t in -U..U, g (point (-σ) t)
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    g (⟨-σ, -U⟩ : ℂ) (⟨σ, U⟩ : ℂ) hg.differentiableOn
  change (((∫ x in -σ..σ, g (point x (-U))) - (∫ x in -σ..σ, g (point x U))) +
    I • R) - I • L = 0 at he
  rw [hedge (-U) (neg_ne_zero.mpr hU.ne'), hedge U hU.ne'] at he
  simp only [smul_eq_mul] at he
  have hei : I*(R-L) = -(side (-U) - side U) := by linear_combination he
  have hrect : R-L = I*(side (-U) - side U) := by
    calc
      _ = (-I)*(I*(R-L)) := by rw [← mul_assoc, neg_mul, Complex.I_mul_I]; simp
      _ = _ := by rw [hei]; ring
  let V := fun p q : ℂ => fun t : ℝ => B p q (point σ t) / point σ t
  let P := fun t : ℝ => 2*σ/(σ^2+t^2)
  have hneg (t : ℝ) : point (-σ) t = -point σ (-t) := by simp [point] <;> ring
  have hsplit (t : ℝ) : g (point σ t) - g (point (-σ) t) =
      (V a b t + V (1-a) (1-b) (-t)) - (P t : ℂ)*c := by
    rw [hgval (point_ne hσ t), hgval (z := point (-σ) t)
      (by rw [hneg]; exact neg_ne_zero.mpr (point_ne hσ (-t))), hneg, B_neg]
    dsimp only [P, V]
    rw [← inverse_pair hσ t]
    simp only [div_eq_mul_inv, inv_neg]
    ring
  have hpt (x : ℝ) : Continuous (fun t : ℝ => point x t) := by unfold point; fun_prop
  have hgi (x : ℝ) : Continuous (fun t : ℝ => g (point x t)) := hg.continuous.comp (hpt x)
  have hV (p q : ℂ) : Continuous (V p q) :=
    ((B_diff p q).continuous.comp (hpt σ)).div (hpt σ) (point_ne hσ)
  have hK : Continuous (fun t : ℝ => V (1-a) (1-b) (-t)) :=
    (hV (1-a) (1-b)).comp continuous_neg
  have hP : Continuous (fun t : ℝ => (P t : ℂ)*c) := by
    dsimp only [P]
    fun_prop (disch := positivity)
  have hrev : (∫ t in -U..U, V (1-a) (1-b) (-t)) =
      ∫ t in -U..U, V (1-a) (1-b) t := by
    simp only [intervalIntegral.integral_comp_neg, neg_neg]
  have hmain : R - L =
      ((∫ t in -U..U, V a b t) + ∫ t in -U..U, V (1-a) (1-b) t) -
        ((4 * Real.arctan (U/σ) : ℝ) : ℂ) * c := by
    calc
      _ = ∫ t in -U..U, (g (point σ t) - g (point (-σ) t)) :=
        (intervalIntegral.integral_sub ((hgi σ).intervalIntegrable _ _)
          ((hgi (-σ)).intervalIntegrable _ _)).symm
      _ = ∫ t in -U..U, ((V a b t + V (1-a) (1-b) (-t)) - (P t : ℂ)*c) :=
        intervalIntegral.integral_congr (fun t _ => hsplit t)
      _ = _ := by
        rw [intervalIntegral.integral_sub (((hV a b).add hK).intervalIntegrable _ _)
          (hP.intervalIntegrable _ _), intervalIntegral.integral_add
          ((hV a b).intervalIntegrable _ _) (hK.intervalIntegrable _ _),
          intervalIntegral.integral_mul_const, hrev]
        dsimp only [P]
        rw [poisson_segment hσ U]
  change (∫ t in -U..U, V a b t) + (∫ t in -U..U, V (1-a) (1-b) t) =
    ((4 * Real.arctan (U/σ) : ℝ) : ℂ) * c + I*(side (-U) - side U)
  linear_combination hrect - hmain

end
end ShiftedZetaBox
```
