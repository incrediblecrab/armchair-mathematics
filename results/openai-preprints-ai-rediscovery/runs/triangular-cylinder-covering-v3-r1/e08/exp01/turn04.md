```lean
set_option maxHeartbeats 2000000 in
theorem corner_anchor_signed_rounding (a b c d e f : ℝ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1)
    (he : e = 0 ∨ e = 1) (hf : f = 0 ∨ f = 1) :
    let E₁ := a+b+d-1
    let E₂ := a+c+e-1
    let E₃ := b+c+f-1
    let E₄ := d+e+f-1
    let P₀ := max E₁ 0 + max E₂ 0 + max E₃ 0 + max E₄ 0
    let N₀ := max (-E₁) 0 + max (-E₂) 0 + max (-E₃) 0 + max (-E₄) 0
    let H := fun m n p : ℝ =>
      |a-m| + |b-n| + |c-p| + |d-p| + |e-n| + |f-m|
    2 * min (H 1 0 0) (min (H 0 1 0) (H 0 0 1)) ≤ 3*P₀ + N₀ := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> norm_num
```
