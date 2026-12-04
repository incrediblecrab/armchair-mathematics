```lean
#check IsCompactOperator.comp_clm
#check IsCompactOperator.clm_comp
#check IsCompactOperator.comp
#check IsCompactOperator.continuous_comp
#check IsCompactOperator.comp_continuous
#check IsCompactOperator.add
#check IsCompactOperator.sub
#check IsCompactOperator.neg
#check IsCompactOperator.smul
#check isCompactOperator_zero
#check ContinuousLinearMap.comp_apply
#check TwoSidedIdeal
#check RingQuot

section MixedCompact
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem mixed_intertwiner_successor (T : F →L[ℂ] F) (R : E →L[ℂ] E)
    (J : E →L[ℂ] F) (n : ℕ) :
    (T ^ (n + 1)).comp J - J.comp (R ^ (n + 1)) =
      T.comp ((T ^ n).comp J - J.comp (R ^ n)) +
        (T.comp J - J.comp R).comp (R ^ n) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [pow_succ' T n, pow_succ' R n]
  change T ((T ^ n) (J x)) - J (R ((R ^ n) x)) =
    T ((T ^ n) (J x) - J ((R ^ n) x)) +
      (T (J ((R ^ n) x)) - J (R ((R ^ n) x)))
  rw [map_sub]
  abel

theorem mixed_product_from_corners (W Z : (E × F) →L[ℂ] (E × F)) :
    W * Z =
      (W.comp (ContinuousLinearMap.inl ℂ E F)).comp ((ContinuousLinearMap.fst ℂ E F).comp Z) +
      (W.comp (ContinuousLinearMap.inr ℂ E F)).comp ((ContinuousLinearMap.snd ℂ E F).comp Z) := by
  apply ContinuousLinearMap.ext
  intro x
  change W (Z x) = W ((Z x).1, 0) + W (0, (Z x).2)
  rw [← map_add]
  simp

end MixedCompact
```
