```lean
#check IsAddFundamentalDomain
#check IsAddFundamentalDomain.lintegral_eq_tsum
#check IsAddFundamentalDomain.lintegral_eq_tsum'
#check IsAddFundamentalDomain.vadd
#check IsAddFundamentalDomain.vadd_of_mem_normalizer
#check MeasureTheory.lintegral_tsum
#check MeasureTheory.lintegral_const_mul
#check MeasureTheory.lintegral_finset_sum
#check MeasureTheory.MeasurePreserving.lintegral_comp
#check MeasureTheory.MeasurePreserving.integral_comp
#check MeasureTheory.lintegral_indicator
#check MeasureTheory.lintegral_const
#check MeasureTheory.setLIntegral_congr_fun
#check Int.floor_neg
#check Int.floor_sub
#check Int.floor_add_intCast
#check Int.floor_eq_iff
#check Finset.sum_fiberwise_eq_sum_filter

open scoped ENNReal

theorem latticeShift_fractional_packing
    {X L : Type*} [Fintype X] [Fintype L] [DecidableEq L]
    (hits : X → L → Prop) [DecidableRel hits]
    (selected : Finset L) (weight : X → ℕ) (cap : L → ℕ)
    (hcover : ∀ x, ∃ l ∈ selected, hits x l)
    (hcap : ∀ l ∈ selected, ∑ x : X, (if hits x l then weight x else 0) ≤ cap l) :
    ∑ x : X, weight x ≤ ∑ l ∈ selected, cap l := by
  calc
    _ ≤ ∑ x : X, ∑ l ∈ selected, (if hits x l then weight x else 0) := by
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨l, hl, hh⟩ := hcover x
      calc
        weight x = (if hits x l then weight x else 0) := (if_pos hh).symm
        _ ≤ _ := Finset.single_le_sum (f := fun l => if hits x l then weight x else 0)
          (fun _ _ => Nat.zero_le _) hl
    _ = _ := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum hcap
```
