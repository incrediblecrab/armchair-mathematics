```lean
open scoped BigOperators

private theorem coherent_affine_pow_deriv (a b : ℂ) (n : ℕ) :
    HasDerivAt (fun z : ℂ => (a + z * b) ^ (n + 1))
      (((n + 1 : ℕ) : ℂ) * a ^ n * b) 0 := by
  simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const b).const_add a).pow (n + 1))

#check HasDerivAt.fun_sum
#check HasDerivAt.sum
#check HasDerivAt.congr_of_eventuallyEq
#check HasDerivAt.unique
#check HasDerivAt.const_mul
#check Finset.mul_sum

private theorem coherent_lower_first_power
    {ι : Type*} [Fintype ι] (n : ℕ) (w A B : ι → ℂ) (h a b : ℂ)
    (H : ∀ s : ℂ, (∑ i, w i * (A i + s * B i) ^ (n + 1)) =
      h * (a + s * b) ^ (n + 1)) :
    (∑ i, w i * (A i ^ n * B i)) = h * (a ^ n * b) := by
  classical
  have hL : HasDerivAt (fun s : ℂ => ∑ i, w i * (A i + s * B i) ^ (n + 1))
      (∑ i, w i * (((n + 1 : ℕ) : ℂ) * A i ^ n * B i)) 0 := by
    exact HasDerivAt.fun_sum fun i _ =>
      (coherent_affine_pow_deriv (A i) (B i) n).const_mul (w i)
  have hR := (coherent_affine_pow_deriv a b n).const_mul h
  rw [show (fun s : ℂ => ∑ i, w i * (A i + s * B i) ^ (n + 1)) =
      (fun s : ℂ => h * (a + s * b) ^ (n + 1)) from funext H] at hL
  have hd := hL.unique hR
  apply mul_left_cancel₀ (show ((n + 1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
  rw [Finset.mul_sum]
  calc
    _ = ∑ i, w i * (((n + 1 : ℕ) : ℂ) * A i ^ n * B i) :=
      Finset.sum_congr rfl fun i _ => by ring
    _ = _ := hd
    _ = _ := by ring
```
