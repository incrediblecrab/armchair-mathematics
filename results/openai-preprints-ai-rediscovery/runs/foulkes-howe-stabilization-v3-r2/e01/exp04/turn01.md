```lean
#check MultilinearMap.mkPiAlgebra
#check MultilinearMap.mkPiAlgebra_apply
#check MultilinearMap.compLinearMap
#check MultilinearMap.codRestrict
#check MultilinearMap.toLinearMap
#check MultilinearMap.toLinearMap_apply
#check Submodule.span_induction
#check Submodule.span_le
#check Submodule.map_subtype_top
#check Submodule.dualAnnihilator
#check Submodule.dualAnnihilator_dualCoannihilator
#check Submodule.exists_le_ker_of_notMem
#check Submodule.exists_dual_map_eq_bot_of_notMem
#check Polynomial.funext
#check Polynomial.coeff_sum
#check Polynomial.coeff_C_mul_X_pow
#check Polynomial.eval_finsetSum
#check Fintype.prod_sum
#check Finset.sum_fiberwise
#check Equiv.Perm.prod_comp
#check Equiv.Perm.card_perm
#check Finset.strongInductionOn
#check Finset.induction_on
#check Function.update_self
#check Function.update_eq_self
#check Finset.prod_univ_succ
#check Pi.add_apply
#check smul_mul_assoc
#check mul_smul_comm
#check smul_pow
#check add_pow

private noncomputable def rpMonML (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W] :
    MultilinearMap ℂ (fun _ : Fin n => W) (SymPow n W) := by
  classical
  let m := (MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ W)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ W)
  exact m.codRestrict (symPowSubmodule n W) (fun w => (symMonomial n W w).property)

private theorem rpMonML_apply (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W]
    (w : Fin n → W) : rpMonML n W w = symMonomial n W w := rfl
```
