```lean
#check WithLp.prodContinuousLinearEquiv
#check WithLp.linearEquiv
#check ContinuousLinearMap.prod
#check ContinuousLinearMap.coprod
#check ContinuousLinearMap.inl
#check ContinuousLinearMap.inr
#check ContinuousLinearMap.fst
#check ContinuousLinearMap.snd
#check ContinuousLinearMap.comp_assoc
#check ContinuousLinearMap.add_comp
#check ContinuousLinearMap.comp_add
#check ContinuousLinearMap.mul_apply
#check Polynomial.induction_on'
#check Polynomial.aeval_monomial
#check Polynomial.aeval_X
#check Polynomial.aeval_C
#check Algebra.algebraMap_eq_smul_one

section
variable (G K : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
#synth InnerProductSpace ℂ (WithLp 2 (G × K))
#synth CompleteSpace (WithLp 2 (G × K))
end
```
