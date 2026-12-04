```lean
theorem fiber_boolSquare {ι K : Type} [Fintype ι] [CommRing K] [CharP K 2]
    (b : ι → K) (e : ι → Bool) :
    (∑ j, if e j then b j else 0) ^ 2 = ∑ j, if e j then b j ^ 2 else 0 := by
  calc
    _ = (frobenius K 2) (∑ j, if e j then b j else 0) := rfl
    _ = ∑ j, (frobenius K 2) (if e j then b j else 0) := map_sum _ _ _
    _ = _ := Finset.sum_congr rfl fun j _ => by cases h : e j <;> simp [h, frobenius_def]

#check FiniteField.pow_card_sub_one_eq_one
#check linearIndependent_iff'
#check Module.Basis.linearIndependent
#check Fintype.linearIndependent_iff
#check Finset.prod_ite_zero
#check Finset.sum_bij
#check Finset.sum_fiberwise
```
