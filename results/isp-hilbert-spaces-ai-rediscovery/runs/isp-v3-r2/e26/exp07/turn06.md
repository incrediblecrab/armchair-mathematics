```lean
open scoped BigOperators

private theorem coherent_affine_pow_deriv (a b : ℂ) (n : ℕ) :
    HasDerivAt (fun z : ℂ => (a + z * b) ^ (n + 1))
      (((n + 1 : ℕ) : ℂ) * a ^ n * b) 0 := by
  first
  | simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const b).const_add a).fun_pow (n + 1))
  | simpa [Pi.pow_def] using ((((hasDerivAt_id (0 : ℂ)).mul_const b).const_add a).pow (n + 1))
  | induction n with
    | zero => simpa using (((hasDerivAt_id (0 : ℂ)).mul_const b).const_add a)
    | succ n ih =>
      have H := ih.mul (((hasDerivAt_id (0 : ℂ)).mul_const b).const_add a)
      convert H using 1 <;> first | (funext z; simp [pow_succ]) | (simp [pow_succ]; ring)

private theorem coherent_lower_first_power
    {ι : Type*} [Fintype ι] (n : ℕ) (w A B : ι → ℂ) (h a b : ℂ)
    (H : ∀ s : ℂ, (∑ i, w i * (A i + s * B i) ^ (n + 1)) =
      h * (a + s * b) ^ (n + 1)) :
    (∑ i, w i * (A i ^ n * B i)) = h * (a ^ n * b) := by
  classical
  have hL : HasDerivAt (fun s : ℂ => ∑ i, w i * (A i + s * B i) ^ (n + 1))
      (∑ i, w i * (((n + 1 : ℕ) : ℂ) * A i ^ n * B i)) 0 :=
    HasDerivAt.fun_sum fun i _ =>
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

theorem coherent_design_mixed_rounding_entry
    {ι : Type*} [Fintype ι] (n : ℕ) (w A B C D : ι → ℂ) (h a b c d : ℂ)
    (H : ∀ s t : ℂ, (∑ i, w i * ((A i + s * B i) * (C i + t * D i)) ^ (n + 1 + 1)) =
      h * ((a + t * c) + s * (b + t * d)) ^ (n + 1 + 1)) :
    ((n + 1 + 1 : ℕ) : ℂ) * (∑ i, (w i * (A i ^ (n + 1) * B i)) * (C i ^ (n + 1) * D i)) =
      h * (((n + 1 : ℕ) : ℂ) * a ^ n * c * b + a ^ (n + 1) * d) := by
  classical
  have hfirst (t : ℂ) :
      (∑ i, (w i * (A i ^ (n + 1) * B i)) * (C i + t * D i) ^ (n + 1 + 1)) =
        h * ((a + t * c) ^ (n + 1) * (b + t * d)) := by
    have H' := coherent_lower_first_power (n + 1)
      (fun i => w i * (C i + t * D i) ^ (n + 1 + 1)) A B h (a + t * c) (b + t * d)
      (fun s => by simpa only [mul_pow, mul_assoc, mul_comm, mul_left_comm] using H s t)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using H'
  have hg : HasDerivAt (fun t : ℂ => b + t * d) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const d).const_add b)
  have hL : HasDerivAt
      (fun t : ℂ => ∑ i, (w i * (A i ^ (n + 1) * B i)) * (C i + t * D i) ^ (n + 1 + 1))
      (∑ i, (w i * (A i ^ (n + 1) * B i)) * (((n + 1 + 1 : ℕ) : ℂ) * C i ^ (n + 1) * D i)) 0 :=
    HasDerivAt.fun_sum fun i _ =>
      (coherent_affine_pow_deriv (C i) (D i) (n + 1)).const_mul _
  rw [funext hfirst] at hL
  have hd := hL.unique (((coherent_affine_pow_deriv a c n).mul hg).const_mul h)
  calc
    _ = ∑ i, (w i * (A i ^ (n + 1) * B i)) *
        (((n + 1 + 1 : ℕ) : ℂ) * C i ^ (n + 1) * D i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by simpa only [zero_mul, add_zero, add_comm, mul_assoc, mul_comm, mul_left_comm] using hd
```
