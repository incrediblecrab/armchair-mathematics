```lean
theorem reflection_mem_disk_iff {c z : ℂ} {r : ℝ} (hc : c.re = 1 / 2) :
    1 - (starRingEnd ℂ) z ∈ Metric.ball c r ↔ z ∈ Metric.ball c r := by
  have he : (1 - (starRingEnd ℂ) z) - c = -((starRingEnd ℂ) (z - c)) := by
    apply Complex.ext <;> simp <;> linarith
  simp only [Metric.mem_ball, dist_eq_norm, he, norm_neg, Complex.norm_conj]

#check riemannZeta_one_sub
#find riemannZeta ((starRingEnd ℂ) _) = _
#find (starRingEnd ℂ) (riemannZeta _) = _
#find riemannZeta _ = ∑' n : ℕ, _
#find ∑' n : ℕ, _ = riemannZeta _
#find (starRingEnd ℂ) (_ ^ (_ : ℂ)) = _
#find (_ : ℂ) ^ ((starRingEnd ℂ) _) = _
#find DifferentiableAt ℂ (fun z : ℂ => (starRingEnd ℂ) (_ ((starRingEnd ℂ) z))) _
#find IsConnected (({_} : Set ℂ)ᶜ)
#check AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
#check DifferentiableOn.analyticOnNhd
```
