```lean
open Set

-- A scalar test for the same rectangle enclosures: if ζ has no zero,
-- its reciprocal cannot be larger inside than everywhere on the boundary.
example {U : Set ℂ} (hU : Bornology.IsBounded U) (ho : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hc : ContinuousOn f (closure U)) {B : ℝ}
    (hb : ∀ w ∈ frontier U, ‖f w‖ ≤ B) {z : ℂ} (hz : z ∈ closure U) :
    ‖f z‖ ≤ B := by
  exact?

#check Complex.norm_le_of_forall_mem_frontier_norm_le
#check Complex.norm_leOn_closure_of_isBounded_of_continuousOn_of_differentiableOn
#check Complex.exists_mem_frontier_isMaxOn_norm
#check Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
#check DifferentiableOn.inv
#check ContinuousOn.inv₀
#check inv_le_inv₀
#check Complex.norm_inv
#check norm_inv
#check IsCompact.exists_isMinOn
```
