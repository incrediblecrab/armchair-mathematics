```lean
#check PiTensorProduct.tprod_one
#check PiTensorProduct.one_def
#check PiTensorProduct.singleAlgHom_apply
#check PiTensorProduct.single
#check PiTensorProduct.prod_single
#check PiTensorProduct.tprod_eq_prod_single
#check PiTensorProduct.lift.tprod
#check PiTensorProduct.lift_tprod
#check PiTensorProduct.tprod_smul
#check MultilinearMap.map_smul_univ
#check MultilinearMap.codRestrict
#check MultilinearMap.map_span
#check MultilinearMap.map_sum_finset
#check Submodule.span_range_subtype
#check Submodule.map_subtype_top
#check Submodule.map_span
#check Matrix.det_vandermonde
#check Matrix.vandermonde
#check Matrix.vandermonde_mulVec
#check Matrix.eq_zero_of_mulVec_eq_zero
#check Matrix.mulVec_injective_iff_isUnit
#check Module.Dual.exists_dual_vector
#check Submodule.dualAnnihilator_dualCoannihilator_eq
#check Submodule.dualAnnihilator
#check Polynomial.funext
#check Polynomial.coeff_X_pow
#check Polynomial.coeff_C_mul_X_pow
#check Polynomial.eval_finset_sum
#check Fin.sum_univ_eq_sum_range
#check Finset.prod_update_of_mem
#check Finset.prod_pi_mulSingle
#find (∏ i, (PiTensorProduct.singleAlgHom _ i) _) = (PiTensorProduct.tprod _) _
#find MultilinearMap _ _ _ → Submodule _ _
#find (∀ _ ∈ _, _ = 0) → _ ∈ Submodule.span _ _
#find (Finset.univ.pi _).card = _
#find _ ∈ Submodule.span _ (Set.range fun x => _ ^ _)
```


