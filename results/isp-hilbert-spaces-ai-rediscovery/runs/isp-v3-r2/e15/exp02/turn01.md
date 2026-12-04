```lean
theorem feedback_resolvent_pairing
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T F R : H →L[ℂ] H) (b L : H →L[ℂ] ℂ) (e x v : H) (z : ℂ)
    (hT : ∀ u, T u = F u + b u • e)
    (hR : ∀ u, R (u - z • F u) = u)
    (hv : v - z • T v = x) :
    (1 - z * b (R e)) * L v =
      (1 - z * b (R e)) * L (R x) + z * L (R e) * b (R x) := by
  have hx : x + (z * b v) • e = v - z • F v := by
    rw [← hv, hT, smul_add, smul_smul]
    abel
  have heq : v = R x + (z * b v) • R e := by
    calc
      v = R (v - z • F v) := (hR v).symm
      _ = R (x + (z * b v) • e) := congrArg (fun w : H => R w) hx.symm
      _ = _ := by rw [map_add, map_smul]
  have hb := congrArg (fun w : H => b w) heq
  have hL := congrArg (fun w : H => L w) heq
  change b v = b (R x + (z * b v) • R e) at hb
  change L v = L (R x + (z * b v) • R e) at hL
  simp only [map_add, map_smul, smul_eq_mul] at hb hL
  linear_combination (1 - z * b (R e)) * hL + z * L (R e) * hb
```
