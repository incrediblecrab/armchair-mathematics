```lean
-- Average the quartic identity over the three choices of middle-plane normal.
-- σ selects which of the two opposite edges is short; it need not be constant.
private def edgeMoment_term (a b c σ : ℝ) : ℝ :=
  let x := (b + σ*c)/2
  let y := (b - σ*c)/2
  a^2 * (x^2 + y^2) + 8*x^2*y^2

private theorem edgeMoment_term_eq (a b c σ : ℝ) (h : σ^2 = 1) :
    edgeMoment_term a b c σ =
      a^2*(b^2+c^2)/2 + (b^2-c^2)^2/2 := by
  calc
    edgeMoment_term a b c σ =
        a^2*(b^2+σ^2*c^2)/2 + (b^2-σ^2*c^2)^2/2 := by
          unfold edgeMoment_term
          ring
    _ = _ := by rw [h]; ring

theorem edgeMoment_quartic_cycle (a b c σ τ υ : ℝ)
    (hσ : σ^2 = 1) (hτ : τ^2 = 1) (hυ : υ^2 = 1) :
    edgeMoment_term a b c σ + edgeMoment_term b c a τ +
      edgeMoment_term c a b υ = a^4+b^4+c^4 := by
  rw [edgeMoment_term_eq _ _ _ _ hσ, edgeMoment_term_eq _ _ _ _ hτ,
    edgeMoment_term_eq _ _ _ _ hυ]
  ring

-- s=|a|, u+v=1-s, u-v=2x. Under saturation (s,u,v) is uniform
-- on the standard triangle. Each summand on the RHS has conditional
-- mean zero on chords parallel to its corresponding triangle edge.
theorem edgeMoment_triangle_kernel (s u v : ℝ) (h : s+u+v=1) :
    s^2+2*(u-v)^2-1/2 =
      (s^2+u^2-4*s*u)/4 + (s^2+v^2-4*s*v)/4 +
      5*(u^2+v^2-4*u*v)/4 := by
  linear_combination (s+u+v+1)/2 * h

-- The cycle fixes E[(s²+8x²-1/2)y²] strictly positive, although the
-- triangle kernel integrates nonpositively against any concave function.
example : (1/15 : ℝ) - 1/360 - (1/2)*(1/8) = 1/720 := by norm_num

#check ConcaveOn.le_map_add_map
#check ConcaveOn.le_map_sub
#check ConcaveOn.secant_mono
#check intervalIntegral.integral_comp_sub_left
#check intervalIntegral.integral_mono_on
#check integral_pow
#check Measure.map_apply
#check Real.map_volume_mul_left
```
