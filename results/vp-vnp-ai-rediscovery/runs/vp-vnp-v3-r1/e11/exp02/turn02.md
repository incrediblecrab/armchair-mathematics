```lean
theorem borchardt_contract_coeff {n : ℕ}
    (A B : Fin n → Fin n → Fin n → ℚ)
    (h : ∀ i j k, (∑ m, B i j m * A i m k) = if j = k then 1 else 0)
    (c : Fin n → Fin n) :
    (∑ m : Fin n → Fin n, (∏ i, B i (c i) (m i)) *
      ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (m i) (σ i)) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, (if c i = σ i then (1 : ℚ) else 0) := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [← Finset.prod_mul_distrib]
  calc
    _ = ∏ i, ∑ m, B i (c i) m * A i m (σ i) := by
      symm
      first | apply Finset.prod_univ_sum | exact?
    _ = _ := Finset.prod_congr rfl fun i _ => h i _ _

#check Matrix.vandermonde
#check Matrix.det_vandermonde_ne_zero
#check Matrix.det_vandermonde
#check Matrix.mul_nonsing_inv
#check Matrix.nonsing_inv_mul
#check Matrix.one_apply
#check Matrix.mul_apply
#check Lagrange.eval_interpolate_at_node
#check Lagrange.degree_interpolate_lt
```
