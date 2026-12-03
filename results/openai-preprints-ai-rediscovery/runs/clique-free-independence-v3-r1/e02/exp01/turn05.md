```lean
-- Grid test: D row blockers, D column blockers, and D² outside cells.
-- Every outside edge shares exactly one blocker. These are the resulting
-- exact A and B, not estimates. The two descent hypotheses are incompatible.
theorem grid_moments_obstruct_descent {D q δ : ℝ} (hD : 8 ≤ D)
    (hq : 0 < q) (hq' : q ≤ 1)
    (hsmall : 2*q*(2*D)*(1+D^δ) ≤ D^2*q^2) :
    ¬ q*(D^2+2*D)*(D^2*(D-2)*q^3) < δ*D*(D^2*q^2)^2 := by
  intro hbad
  have hDpos : 0 < D := by linarith
  have hcancel : (D^2-4)*(D^3*q^4) < (δ*D^2)*(D^3*q^4) := by
    linarith only [hbad]
  have hδ := lt_of_mul_lt_mul_right hcancel (show 0 ≤ D^3*q^4 by positivity)
  have hc : (4*(1+D^δ))*(q*D) ≤ (D*q)*(q*D) := by
    linarith only [hsmall]
  have hupper := le_of_mul_le_mul_right hc (mul_pos hq hDpos)
  have hDq : D*q ≤ D := by simpa using mul_le_mul_of_nonneg_left hq' hDpos.le
  have hlog := Real.log_pos (show 1 < D by linarith)
  have hlog' := Real.log_le_sub_one_of_pos hDpos
  have hgap : (1-δ)*Real.log D ≤ 1/2 := by
    by_cases h : δ ≤ 1
    · have h₁ := mul_le_mul_of_nonneg_left (show Real.log D ≤ D by linarith)
          (sub_nonneg.mpr h)
      have h₂ : (1-δ)*D ≤ 1/2 := by
        apply le_of_mul_le_mul_right (a := D)
        · nlinarith only [hδ, hD]
        · exact hDpos
      linarith
    · have := mul_nonpos_of_nonpos_of_nonneg (show 1-δ ≤ 0 by linarith) hlog.le
      linarith
  have hexp := Real.add_one_le_exp ((δ-1)*Real.log D)
  have hf : 1/2 ≤ Real.exp ((δ-1)*Real.log D) := by linarith
  have hid : D^δ = D * Real.exp ((δ-1)*Real.log D) := by
    rw [Real.rpow_def_of_pos hDpos]
    conv_lhs => rw [show Real.log D * δ = Real.log D + (δ-1)*Real.log D by ring]
    rw [Real.exp_add, Real.exp_log hDpos]
  rw [hid] at hupper
  nlinarith only [mul_le_mul_of_nonneg_left hf hDpos.le, hupper, hDq, hDpos]

#check SimpleGraph.IsRegularOfDegree
#check SimpleGraph.degree_eq_card_neighborSet
#check SimpleGraph.neighborFinset_eq_filter
#check Fintype.card_congr
#check SimpleGraph.IsIndepSet.mono
```
