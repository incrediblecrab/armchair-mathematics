```lean
noncomputable section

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

theorem edgeMoment_triangle_kernel (s u v : ℝ) (h : s+u+v=1) :
    s^2+2*(u-v)^2-1/2 =
      (s^2+u^2-4*s*u)/4 + (s^2+v^2-4*s*v)/4 +
      5*(u^2+v^2-4*u*v)/4 := by
  linear_combination (s+u+v+1)/2 * h

-- A chord test with a double zero at both endpoints. In the interior
-- its centered difference has an exact fourth-order remainder.
theorem edgeMoment_chord_difference (p q d : ℝ) :
    ((p+d)^2*(q-d)^2 + (p-d)^2*(q+d)^2 - 2*p^2*q^2)/2 =
      d^2 * (p^2+q^2-4*p*q) + d^4 := by ring

theorem edgeMoment_cycle_obstruction (A B C H : ℝ)
    (hA : A = 1/15) (hB : B = 1/360) (hC : C = 1/8)
    (hcycle : H + B + C/2 = A) : 0 < H := by linarith

end

#check MeasureTheory.Measure.map_prod_map
#check MeasureTheory.Measure.prod_map_map
#check MeasureTheory.Measure.prod_smul_left
#check MeasureTheory.Measure.smul_prod
#check MeasureTheory.Measure.volume_eq_prod
#check MeasureTheory.Measure.map_mono
#check MeasureTheory.Measure.map_map
#check MeasureTheory.Measure.map_prod_mk_left
#check MeasureTheory.tendsto_integral_of_dominated_convergence
```
