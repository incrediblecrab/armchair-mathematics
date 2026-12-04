```lean
namespace FirstZeroDisk

theorem unique_fixed_point_on_disk {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hc : ‖f c - c‖ ≤ r / 2)
    (hcont : ContinuousOn f (Metric.closedBall c r))
    (hlip : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
      ‖f x - f y‖ ≤ ‖x - y‖ / 2) :
    ∃! x, x ∈ Metric.closedBall c r ∧ f x = x := by
  have hcD : c ∈ Metric.closedBall c r := by simpa using hr
  have hmap (x : ℂ) (hx : x ∈ Metric.closedBall c r) :
      f x ∈ Metric.closedBall c r := by
    have hxc : ‖x - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖f x - c‖ ≤ ‖f x - f c‖ + ‖f c - c‖ := norm_sub_le _ _ _
      _ ≤ r := by linarith [hlip x hx c hcD]
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall c r).exists_isMinOn ⟨c, hcD⟩
    (show ContinuousOn (fun y => ‖f y - y‖) (Metric.closedBall c r) from
      (hcont.sub continuousOn_id).norm)
  have hm : ‖f x - x‖ ≤ ‖f (f x) - f x‖ := by
    first | exact hmin (hmap x hx) | exact hmin (f x) (hmap x hx)
  have hfx : f x = x := sub_eq_zero.mp (norm_eq_zero.mp (by
    linarith [hlip (f x) (hmap x hx) x hx, norm_nonneg (f x - x)]))
  refine ⟨x, ⟨hx, hfx⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  have h := hlip y hy x hx
  rw [hfy, hfx] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y - x)]))

end FirstZeroDisk

#check Convex.norm_image_sub_le_of_norm_deriv_le
#check differentiableAt_riemannZeta
#check Complex.abs_re_le_norm
#find _ → analyticOrderAt _ _ = 1
#find analyticOrderAt _ _ = 1 ↔ _
#find analyticOrderAt _ _ = (↑_ : ℕ∞) ↔ _
```
