```lean
#check completedRiemannZeta
#check completedRiemannZeta₀
#check analyticOrderAt
#check analyticOrderAt_eq_natCast
#check AnalyticAt.analyticOrderAt_eq_natCast
#find analyticOrderAt _ _ = (_ : ℕ) ↔ _
#find AnalyticAt ℂ _ _ → analyticOrderAt (deriv _) _ = _
#find Differentiable ℂ completedRiemannZeta₀
#find completedRiemannZeta (1 - _) = completedRiemannZeta _
#check Complex.windingNumber
#check Complex.integral_boundary_rect_of_differentiableOn
#check Complex.integral_boundary_rect_of_hasFDerivAt_real_off_countable
```
