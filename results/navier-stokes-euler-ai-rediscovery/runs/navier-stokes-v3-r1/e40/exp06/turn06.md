```lean
theorem response_bilinear_ball_bounds
    {X : Type*} [NormedAddCommGroup X] (B : X →+ X →+ X) (c : X)
    {β μ R : ℝ} (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hR : 0 ≤ R)
    (hb : ∀ a b, ‖B a b‖ ≤ β * ‖a‖ * ‖b‖)
    (hc₁ : ∀ a, ‖B c a‖ ≤ μ * ‖a‖)
    (hc₂ : ∀ a, ‖B a c‖ ≤ μ * ‖a‖) :
    (∀ x ∈ Metric.closedBall c R, ‖B x x‖ ≤ β * R^2 + μ * (2*R + ‖c‖)) ∧
    (∀ x ∈ Metric.closedBall c R, ∀ y ∈ Metric.closedBall c R,
      dist (B x x) (B y y) ≤ (2*μ + 2*β*R) * dist x y) := by
  have hfour (a b d e : X) :
      ‖a+b+d+e‖ ≤ ‖a‖+‖b‖+‖d‖+‖e‖ := by
    linarith [norm_add_le a b, norm_add_le (a+b) d, norm_add_le (a+b+d) e]
  constructor
  · intro x hx
    have hr : ‖x-c‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have he : B x x = B c c + B c (x-c) + B (x-c) c + B (x-c) (x-c) := by
      simp only [map_sub, AddMonoidHom.sub_apply]
      abel
    calc
      ‖B x x‖ = _ := congrArg norm he
      _ ≤ _ := hfour _ _ _ _
      _ ≤ μ * ‖c‖ + μ * ‖x-c‖ + μ * ‖x-c‖ + β * ‖x-c‖ * ‖x-c‖ :=
        add_le_add (add_le_add (add_le_add (hc₁ c) (hc₁ _)) (hc₂ _)) (hb _ _)
      _ ≤ μ * ‖c‖ + μ * R + μ * R + β * R * R := by gcongr
      _ = _ := by ring
  · intro x hx y hy
    have hr : ‖x-c‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    have hs : ‖y-c‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
    have he : B x x - B y y =
        B (x-y) c + B c (x-y) + B (x-y) (x-c) + B (y-c) (x-y) := by
      simp only [map_sub, AddMonoidHom.sub_apply]
      abel
    rw [dist_eq_norm, dist_eq_norm, he]
    calc
      _ ≤ _ := hfour _ _ _ _
      _ ≤ μ * ‖x-y‖ + μ * ‖x-y‖ + β * ‖x-y‖ * ‖x-c‖ + β * ‖y-c‖ * ‖x-y‖ :=
        add_le_add (add_le_add (add_le_add (hc₂ _) (hc₁ _)) (hb _ _)) (hb _ _)
      _ ≤ μ * ‖x-y‖ + μ * ‖x-y‖ + β * ‖x-y‖ * R + β * R * ‖x-y‖ := by gcongr
      _ = _ := by ring
```
