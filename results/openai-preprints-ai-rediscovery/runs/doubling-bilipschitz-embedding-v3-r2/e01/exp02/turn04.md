```lean
set_option maxHeartbeats 2000000 in
theorem loop_quarter_budget (h q t : ℝ)
    (hq : q = 0 ∨ q = h ∨ q = 2*h ∨ q = 3*h)
    (ht : q ≤ t) (ht' : t ≤ q+h) :
    2 * max 0 (min (t-h) (3*h-t)) + min (t-q) (q+h-t) ≤
      min t (4*h-t) := by
  rcases hq with rfl | rfl | rfl | rfl <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith
```
