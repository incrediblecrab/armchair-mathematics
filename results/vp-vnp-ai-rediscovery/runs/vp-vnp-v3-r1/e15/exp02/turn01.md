```lean
theorem flow_readout {V E I : Type} [Fintype E] [Fintype I]
    (o : E) (q : E → MvPolynomial V (ZMod 2))
    (H : I → E → MvPolynomial V (ZMod 2)) (t : I → Equiv.Perm E)
    (h : ∀ e, e ≠ o → q e = ∑ i, (H i e + H i (t i e))) :
    (∑ e, q e) = q o + ∑ i, (H i o + H i (t i o)) := by
  classical
  let D (e : E) := ∑ i, (H i e + H i (t i e))
  have hz : (∑ e, D e) = 0 := by
    dsimp only [D]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_add_distrib, (t i).sum_comp (H i), CharTwo.add_self_eq_zero]
  calc
    (∑ e, q e) = ∑ e, (q e + D e) := by
      rw [Finset.sum_add_distrib, hz, add_zero]
    _ = q o + D o := by
      apply Finset.sum_eq_single o
      · intro e _ he
        change q e + (∑ i, (H i e + H i (t i e))) = 0
        rw [h e he, CharTwo.add_self_eq_zero]
      · simp
```
