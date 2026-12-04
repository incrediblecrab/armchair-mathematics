```lean
#check MvPolynomial.pderiv_monomial
#check MvPolynomial.X_mul_monomial
#check MvPolynomial.monomial_mul
#check MvPolynomial.monomial_add
#check MvPolynomial.monomial_sub
#check MvPolynomial.monomial_eq
#check MvPolynomial.eval_monomial
#check MvPolynomial.eval₂Hom
#check MvPolynomial.eval
#check Finsupp.sub_add_single_one_cancel
#check Finsupp.tsub_add_cancel_of_le
#check Finsupp.single_le_iff
#check Finsupp.single_apply
#check Finset.prod_univ_sum
#check Fintype.prod_sum
#check Finset.prod_sum
#check Finset.prod_bij
#check Finset.sum_bij
#check Finset.prod_image
#check Finset.sum_apply
#check Finsupp.finset_sum_apply
#check ZMod.natCast_eq_zero_iff
#check ZMod.natCast_mod

private theorem projector3_scalar (a : ZMod 3) :
    1 - a * a = if a = 0 then 1 else 0 := by
  fin_cases a <;> decide
```
