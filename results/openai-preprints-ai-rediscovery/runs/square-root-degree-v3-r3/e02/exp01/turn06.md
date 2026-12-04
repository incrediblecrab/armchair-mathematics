```lean
theorem hl_counts_four (a b c d e : ℤ)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 4) (hc : 0 ≤ c ∧ c ≤ 6)
    (hd : 0 ≤ d ∧ d ≤ 4) (he : 0 ≤ e ∧ e ≤ 1)
    (h3 : 4*a - 2*b + 2*d - 4*e = 0) (h4 : a-b+c-d+e = 0)
    (u v : Bool) :
    let m := 16 - 2*(a+b+c+d+e)
    let h := -2*(4*a+2*b-2*d-4*e)
    let p := -2*(6*a-2*c+6*e)
    let i : ℤ := if u then -1 else 1
    let j : ℤ := if v then -1 else 1
    i*h + j*(m+p) ≤ 16 ∧ i*h + j*(3*m-p) ≤ 48 := by
  cases u <;> cases v <;> dsimp <;> constructor <;> omega

#check Finset.powersetCard
#check Finset.card_powersetCard
#check Finset.powersetCard_eq_filter
#check Finset.mem_powersetCard
#check Finset.powersetCard_succ_insert
#check Finset.sum_fiberwise
#check Finset.sum_fiberwise_of_maps_to
#check Finset.sum_bij'
#check Finset.card_bij'
#check Finset.card_sdiff_of_subset
#check Fintype.sum_equiv
#check Nat.choose_mul
#check Nat.choose_mul_factorial_mul_factorial
#check Equiv.finsetCongr
#check Finset.sum_powerset
#check Finset.sum_powersetCard
#check Finset.prod_one_add
#check Finset.prod_add
#check Finset.sum_div
#check Fintype.prod_sum_type
#check Finset.sum_filter
#check Finset.sum_comm
#check Finset.sum_const_nat
```
