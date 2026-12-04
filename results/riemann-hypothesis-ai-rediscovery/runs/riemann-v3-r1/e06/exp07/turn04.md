```lean
#check LSeries
#check LSeries.term
#check ArithmeticFunction.moebius
#find LSeries _ _ * riemannZeta _ = 1
#find _ → LSeries _ _ = (riemannZeta _)⁻¹
#find _ → LSeries _ _ = riemannZeta _
#find _ → LSeriesSummable _ _
#find _ → LSeries _ _ * LSeries _ _ = _
#find Filter.Tendsto (fun s : ℂ => (s - 1) * riemannZeta s) _ _
#find Set.Countable _ → IsPreconnected (_ \ _ : Set ℂ)
#find _ → _ → IsPathConnected (_ \ _ : Set ℂ)
#find AnalyticAt ℂ (fun z : ℂ => ∑' n : ℕ, _ * z ^ n) _
#check Complex.differentiableOn_tsum_of_summable_norm
#check AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
#check Complex.taylorSeries_eq_on_ball'

theorem mobius_coordinate_disk {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖(s - 2) / (s + 1)‖ < 1 := by
  have hn : s + 1 ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp [Complex.add_re] at this
    linarith
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hn)]
  by_contra! h
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [Complex.sq_norm, Complex.sq_norm] at hh
  norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im] at hh
  nlinarith
```
