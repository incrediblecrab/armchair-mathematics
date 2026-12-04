```lean
namespace AffineClause

def bitVal {R : Type*} [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

/-- Nine affine factors, with `z` the sole auxiliary bit of this clause. -/
def row {R : Type*} [CommRing R] (ω z a b c : R) : R :=
  let L := fun t => 1 + (ω - 1) * t
  L z * L z * L (z+a) * L (z+b) * L (z+c) *
    L (z+a+b) * L (z+a+c) * L (z+b+c) * L (z+a+b+c)

theorem sum_row {R : Type*} [CommRing R] [CharP R 2]
    (ω : R) (hω : ω ^ 2 + ω = 1) (a b c : Bool) :
    (∑ z : Bool, row ω (bitVal z) (bitVal a) (bitVal b) (bitVal c)) =
      if a || b || c then 1 else 0 := by
  have h3 : ω ^ 3 = 1 := by
    calc
      ω ^ 3 = ω ^ 2 * ω := by ring
      _ = (ω ^ 2 + ω) * ω + ω ^ 2 := by
        rw [add_mul, ← pow_two ω, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = 1 := by rw [hω, one_mul, add_comm, hω]
  have hfalse : 1 + ω ^ 9 = 0 := by
    calc
      1 + ω ^ 9 = 1 + (ω ^ 3) ^ 3 := by ring
      _ = 0 := by rw [h3, one_pow, CharTwo.add_self_eq_zero]
  have htrue : ω ^ 4 + ω ^ 5 = 1 := by
    calc
      _ = ω ^ 3 * ω + ω ^ 3 * ω ^ 2 := by ring
      _ = 1 := by rw [h3, one_mul, one_mul, add_comm, hω]
  have hL : 1 + (ω - 1) = ω := by abel
  cases a <;> cases b <;> cases c <;>
    simp [Fintype.sum_bool, row, bitVal, CharTwo.add_self_eq_zero, hL] <;>
    first | linear_combination hfalse | linear_combination htrue

/-- Weighted 3-CNF summation is exactly an unrestricted product-of-affine-forms
Boolean sum when the literals are bits or their negations and the weight is
itself a product of affine forms. There is one extra bit per clause, and no
coefficient extraction or interpolation. -/
theorem weighted_cnf_sum {E J R : Type*} [Fintype E] [Fintype J]
    [CommRing R] [CharP R 2] (ω : R) (hω : ω ^ 2 + ω = 1)
    (a b c : E → J → Bool) (weight : E → R) :
    (∑ e : E, ∑ z : J → Bool, weight e *
      ∏ j, row ω (bitVal (z j)) (bitVal (a e j)) (bitVal (b e j)) (bitVal (c e j))) =
    ∑ e : E, if ∀ j, (a e j || b e j || c e j) = true then weight e else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro e _
  calc
    _ = weight e * ∏ j, ∑ z : Bool,
        row ω (bitVal z) (bitVal (a e j)) (bitVal (b e j)) (bitVal (c e j)) := by
      rw [Fintype.prod_sum, Finset.mul_sum]
    _ = weight e * ∏ j, (if a e j || b e j || c e j then (1 : R) else 0) := by
      simp only [sum_row ω hω]
    _ = _ := by
      by_cases h : ∀ j, (a e j || b e j || c e j) = true
      · simp [h]
      · obtain ⟨j, hj⟩ := Classical.not_forall.mp h
        rw [if_neg h]
        apply mul_eq_zero_of_right
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

end AffineClause
```
