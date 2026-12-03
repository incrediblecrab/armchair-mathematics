```lean
open Polynomial
open scoped BigOperators

#check Polynomial.Splits.eval_eq_prod_roots
#check Polynomial.Splits.eq_prod_roots
#check Polynomial.eval_multiset_prod
#check IsAlgClosed.splits
#check Polynomial.roots_card
#check Polynomial.card_roots'
#check Polynomial.IsRoot.norm_le
#check Polynomial.cauchyBound
#check Polynomial.continuous_roots
#check Polynomial.exists_roots_norm_sub_lt
#check Polynomial.eval_eq_sum_range
#check Polynomial.eval₂_at_apply
#check IsPreconnected.subset_left_of_subset_union
#check IsPreconnected.subset_left_of_disjoint
#check isPreconnected_Icc
#check Metric.isOpen_iff
#check Complex.continuous_im
#check Multiset.prod_le_prod
#check Multiset.prod_map_le_prod_map

#find ∀ (p : Polynomial ℂ), p.eval _ = p.leadingCoeff * _
#find ∀ (p : Polynomial ℂ), _ ∈ p.roots → ‖_‖ ≤ _
```
