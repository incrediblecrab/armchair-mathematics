```lean
open Matrix Polynomial
open scoped BigOperators

#check Matrix.det_one_add_mul_comm
#check Matrix.det_one_add_replicateCol_mul_replicateRow
#check Matrix.det_one_add_vecMulVec
#check Matrix.det_vecMulVec
#check Matrix.vecMulVec
#check Matrix.det_mul
#check Matrix.det_one_add_mul
#check Matrix.det_mul_comm
#check Matrix.det_of_upperTriangular
#check Matrix.det_of_lowerTriangular
#check Matrix.det_of_upperTriangular
#check Matrix.BlockTriangular
#check Matrix.BlockTriangular.det
#check Matrix.det_of_upperLeft
#check Matrix.det_apply
#check Matrix.mul_vecMulVec
#check Matrix.vecMulVec_mul
#check Matrix.mulVec_mulVec
#check Matrix.mulVec_add
#check Matrix.add_mulVec
#check Matrix.vecMulVec_mulVec
#check Matrix.det_fromBlocks₁₁
#check Matrix.det_succ_row_zero
#check Matrix.det_succ_column_zero
#check Matrix.det_updateCol_sum
#check Matrix.det_updateRow_sum
#check Matrix.det_updateCol_smul
#check Matrix.det_updateCol_add
#check Matrix.charpoly
#check Polynomial.sum_roots_eq_nextCoeff
#check Polynomial.coeff_eq_esymm_roots_of_card
#check Polynomial.roots_map
#check MvPolynomial.IsHomogeneous.eval₂
#check MvPolynomial.IsHomogeneous.eval₂_smul
#check MvPolynomial.IsHomogeneous.eval_smul
#check MvPolynomial.IsHomogeneous.eval₂Hom_smul
#check MvPolynomial.as_sum
#check MvPolynomial.induction_on
#check MvPolynomial.induction_on'
#check MvPolynomial.monomial_eq
#check Finset.prod_list_map_count
#check Multiset.prod_map_count
#check Finsupp.prod
```

