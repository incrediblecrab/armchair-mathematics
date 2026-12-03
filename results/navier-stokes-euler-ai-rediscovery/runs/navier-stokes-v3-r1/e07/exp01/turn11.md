```lean
open MeasureTheory Set
open scoped ENNReal

private abbrev ZoomSpace := EuclideanSpace ℝ (Fin 3)

theorem zoom_integral_translate (g : ZoomSpace → ℝ) (c : ZoomSpace)
    {r : ℝ} (hr : 0 < r) :
    (∫ y : ZoomSpace, g (c + r • y)) = (r^3)⁻¹ * ∫ x, g x := by
  have hd : Module.finrank ℝ ZoomSpace = 3 := by simp [ZoomSpace]
  calc
    _ = |(r ^ Module.finrank ℝ ZoomSpace)⁻¹| • ∫ z, g (c+z) :=
      volume.integral_comp_smul (fun z => g (c+z)) r
    _ = _ := by
      rw [hd, integral_add_left_eq_self, abs_of_pos (inv_pos.mpr (pow_pos hr 3))]
      rfl

theorem terminal_zoom_cube (u : ZoomSpace → ZoomSpace) (c : ZoomSpace)
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (∫ y in Metric.ball (0 : ZoomSpace) R, ‖r • u (c + r • y)‖^3) =
      ∫ x in Metric.ball c (r*R), ‖u x‖^3 := by
  classical
  let s := Metric.ball c (r*R)
  let g := s.indicator (fun x => ‖u x‖^3)
  have he (y : ZoomSpace) : c + r • y ∈ s ↔ y ∈ Metric.ball (0 : ZoomSpace) R := by
    simp [s, Metric.mem_ball, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hr]
  have hi (y : ZoomSpace) :
      (Metric.ball (0 : ZoomSpace) R).indicator (fun z => ‖r • u (c + r • z)‖^3) y =
        r^3 * g (c + r • y) := by
    by_cases h : y ∈ Metric.ball (0 : ZoomSpace) R
    · simp [g, h, (he y).2 h, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
    · simp [g, h, mt (he y).1 h]
  calc
    _ = ∫ y, (Metric.ball (0 : ZoomSpace) R).indicator (fun z => ‖r • u (c+r • z)‖^3) y :=
      (integral_indicator measurableSet_ball).symm
    _ = ∫ y, r^3 * g (c + r • y) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hi
    _ = ∫ x, g x := by
      rw [integral_const_mul, zoom_integral_translate g c hr]
      field_simp [hr.ne']
    _ = _ := integral_indicator measurableSet_ball

theorem force_zoom_square (f : ZoomSpace → ℝ → ZoomSpace) (c : ZoomSpace)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∫ y : ZoomSpace, ‖r^3 • f (c + r • y) t‖^2) = r^3 * ∫ x, ‖f x t‖^2 := by
  calc
    _ = ∫ y : ZoomSpace, (r^3)^2 * ‖f (c + r • y) t‖^2 := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr 3), mul_pow]
    _ = _ := by
      rw [integral_const_mul, zoom_integral_translate (fun x => ‖f x t‖^2) c hr]
      field_simp [hr.ne']
```
