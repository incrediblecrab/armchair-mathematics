```lean
-- The long-coordinate slice has support of length L=1-s, density at
-- most 1/s. Packing at the two ends gives the first term on the left.
theorem edgeTilt_slice_slack (s : ℝ) (hs : 0 < s) :
    ((1-s)^3 - (1-2*s)^3)/(12*s) - (3*s/16 - 7*s^2/24) =
      (1-2*s)*(4-7*s)/16 := by
  field_simp
  ring

-- A concave nonnegative residual H at (s,d) creates a plateau of
-- height e*H and width (1-e)/2 on the slice t=e*s+(1-e)/2.
-- Combine its mass with the slice slack, then take e down to zero.
theorem edgeTilt_seam_barrier (s H : ℝ) (hs : 0 ≤ s) (hs' : s < 1/2)
    (h : ∀ e : ℝ, 0 < e → e < 1 →
      let t := e*s + (1-e)/2
      e*H*(1-e)/2 ≤ t*((1-2*t)*(4-7*t)/16)) :
    H ≤ (1-2*s)/32 := by
  let F : ℝ → ℝ := fun e =>
    let t := e*s + (1-e)/2
    t*((1-2*s)*(4-7*t)/16) - H*(1-e)/2
  have hp (e : ℝ) (he : 0 < e) (he' : e < 1) : 0 ≤ F e := by
    have hh := h e he he'
    dsimp only at hh
    apply nonneg_of_mul_nonneg_right (a := e) _ he
    dsimp only [F]
    linarith only [show e * (((e*s+(1-e)/2)*((1-2*s)*(4-7*(e*s+(1-e)/2))/16)) -
      H*(1-e)/2) =
      (e*s+(1-e)/2)*((1-2*(e*s+(1-e)/2))*(4-7*(e*s+(1-e)/2))/16) -
      e*H*(1-e)/2 by ring, hh]
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hclosed : IsClosed {e | 0 ≤ F e} := isClosed_le continuous_const hc
  have hsub : Ioo (0:ℝ) 1 ⊆ {e | 0 ≤ F e} := fun e he => hp e he.1 he.2
  have hzero : (0:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
    exact ⟨le_rfl, by norm_num⟩
  have hf : 0 ≤ F 0 := (closure_minimal hsub hclosed) hzero
  dsimp only [F] at hf
  linarith

-- Write b for the smaller omitted coordinate near the seam corner.
-- The barrier gives a linear rate of vanishing of the second moment.
theorem edgeTilt_corner_variance (s b M : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/2)
    (hb : 0 ≤ b)
    (h : M ≤ 3*s/16 - s^2/4 - (s/2-b)^2/2 + (1-2*s)/32) :
    M ≤ (1/2-s)/4 + b/4 := by
  nlinarith only [h, sq_nonneg (s-1/2), sq_nonneg b,
    mul_nonneg (sub_nonneg.mpr hs') hb]
```
