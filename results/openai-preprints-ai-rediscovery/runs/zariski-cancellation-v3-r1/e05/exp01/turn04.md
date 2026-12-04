```lean
namespace SliceCounting

theorem slice_fiber_count {K V : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype V] (d : ℕ) (hd : d ≠ 0) (F : K → V → K) (c : K) :
    (∑ x : K, ∑ z : V, ∑ y : K,
      if x ^ d * y + F x z = c then (1 : ℕ) else 0) =
      (Fintype.card K - 1) * Fintype.card V +
        Fintype.card K * ∑ z : V, if F 0 z = c then 1 else 0 := by
  classical
  have hy (x : K) (hx : x ≠ 0) (z : V) :
      (∑ y : K, if x ^ d * y + F x z = c then (1 : ℕ) else 0) = 1 := by
    have he (y : K) : x ^ d * y + F x z = c ↔ y = (c - F x z) / x ^ d := by
      rw [eq_div_iff (pow_ne_zero d hx), mul_comm y]
      constructor <;> intro h <;> linear_combination h
    simp [he]
  let T (x : K) : ℕ := ∑ z : V, ∑ y : K,
    if x ^ d * y + F x z = c then 1 else 0
  have haway : ∀ x ∈ Finset.univ.erase (0 : K), T x = Fintype.card V := by
    intro x hx
    simp [T, hy x (Finset.mem_erase.mp hx).1]
  have hzero : T 0 = Fintype.card K * ∑ z : V, if F 0 z = c then 1 else 0 := by
    simp only [T, zero_pow hd, zero_mul, zero_add, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  change (∑ x : K, T x) = _
  rw [← Finset.sum_erase_add (s := Finset.univ) T (Finset.mem_univ (0 : K)),
    Finset.sum_congr rfl haway, hzero]
  simp [Finset.card_erase_of_mem, nsmul_eq_mul]

theorem uniform_restriction {K V : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype V] (d : ℕ) (hd : d ≠ 0) (F : K → V → K) (U : ℕ)
    (hu : ∀ c : K, (∑ x : K, ∑ z : V, ∑ y : K,
      if x ^ d * y + F x z = c then (1 : ℕ) else 0) = U) (c : K) :
    (∑ z : V, if F 0 z = c then (1 : ℕ) else 0) =
      ∑ z : V, if F 0 z = 0 then 1 else 0 := by
  have h := (hu c).trans (hu 0).symm
  simp only [slice_fiber_count d hd F] at h
  exact Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := K)) (Nat.add_left_cancel h)

end SliceCounting
```
