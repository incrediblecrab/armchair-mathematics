```lean
-- Deterministic step after the joint certificate: x is the independence
-- number of the surviving graph and d is its actual average degree.
theorem thinning_ratio_improves
    {v t x d D n s q A B δ : ℝ}
    (hv : 0 < v) (hx : 0 ≤ x) (hxt : x ≤ t)
    (hd : 0 ≤ d) (hD : 1 < D) (hn : 0 < n) (hs : 0 < s)
    (hq : 0 < q) (hA : 0 < A) (hδ : 0 < δ)
    (hgreedy : v ≤ x * (1 + d))
    (hsmall : 2 * q * s * (1 + D ^ δ) ≤ A)
    (hlinear : A * t ≤ 2 * q * s * v)
    (hproduct : A^2 * t * (v * d) ≤ q * s * B * v^2)
    (hoverlap : q * n * B < δ * D * A^2) :
    x * d / (v * Real.log d) < s * D / (n * Real.log D) := by
  have ht : 0 ≤ t := hx.trans hxt
  have hscale : v ≤ t * (1 + d) :=
    hgreedy.trans (mul_le_mul_of_nonneg_right hxt (by linarith))
  have htpos : 0 < t := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ 1 + d by linarith)
    linarith
  have hdl : D ^ δ ≤ d := by
    have h₁ := mul_le_mul_of_nonneg_right hsmall ht
    have h₂ := mul_le_mul_of_nonneg_left hscale (show 0 ≤ 2*q*s by positivity)
    have h₃ : (2*q*s*t) * (1+D^δ) ≤ (2*q*s*t) * (1+d) := by
      linarith only [h₁, hlinear, h₂]
    have := le_of_mul_le_mul_left h₃ (show 0 < 2*q*s*t by positivity)
    linarith
  have hDpos : 0 < D := by linarith
  have hlogD := Real.log_pos hD
  have hlog : δ * Real.log D ≤ Real.log d := by
    simpa only [Real.log_rpow hDpos] using
      (Real.log_le_log (Real.rpow_pos_of_pos hDpos δ) hdl)
  have hlogd : 0 < Real.log d := lt_of_lt_of_le (mul_pos hδ hlogD) hlog
  have hcancel : (A^2 * (t*d)) * v ≤ (q*s*B*v) * v := by
    linarith only [hproduct]
  have htd := le_of_mul_le_mul_right hcancel hv
  have hxd := mul_le_mul_of_nonneg_right hxt hd
  have hm : A^2 * (x*d) ≤ q*s*B*v :=
    (mul_le_mul_of_nonneg_left hxd (sq_nonneg A)).trans htd
  have hp : (A^2) * (x*d*n) < (A^2) * (δ*D*s*v) := by
    have h₁ := mul_le_mul_of_nonneg_right hm hn.le
    have h₂ := mul_lt_mul_of_pos_right hoverlap (mul_pos hs hv)
    linarith only [h₁, h₂]
  have hstrict := lt_of_mul_lt_mul_left hp (sq_nonneg A)
  rw [div_lt_div_iff₀ (mul_pos hv hlogd) (mul_pos hn hlogD)]
  have h₁ := mul_lt_mul_of_pos_right hstrict hlogD
  have h₂ := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ s*D*v by positivity)
  linarith only [h₁, h₂]

#check SimpleGraph.IsIndepSet
#check SimpleGraph.isIndepSet_iff
#check SimpleGraph.IsIndepSet.card_le_indepNum
#check SimpleGraph.CliqueFree
#check SimpleGraph.IsNClique
#check SimpleGraph.neighborFinset
#check SimpleGraph.commonNeighbors
#check thinning_joint_certificate
```
