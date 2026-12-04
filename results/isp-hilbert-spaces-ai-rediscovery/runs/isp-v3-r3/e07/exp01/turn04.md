```lean
#check exists_hilbertBasis
#check HilbertBasis.exists_hilbertBasis
#find ∃ (s : Set _) (b : HilbertBasis s _ _), _
#find Nonempty (HilbertBasis _ _ _)
#check Orthonormal.countable
#check Orthonormal.isDiscrete_range
#check HilbertBasis.dense_span
#check HilbertBasis.orthonormal
#check HilbertBasis.toOrthonormalBasis
#check HilbertBasis.ofRepr
#check Equiv.ofCountable
#check nonempty_equiv_of_countable
#check Countable.toEncodable
#check Denumerable.ofEncodableOfInfinite
#check lp.domCongr
#check lp.domCongrₗᵢ
#check lp.single
#check lp.hasSum_single
#check lp.tsum_single
#check lp.evalCLM
#find (_ ≃ _) → (↥(lp _ _) ≃ₗᵢ[_] ↥(lp _ _))
#find Dense ((Submodule.span _ (Set.range _)) : Set _)
#find (Submodule.span _ _).topologicalClosure = ⊤
#find Set.Countable _ → TopologicalSpace.SeparableSpace ↥(Submodule.span _ _)
#check TopologicalSpace.SeparableSpace.of_denseRange
#check TopologicalSpace.IsSeparable.closure
#check Set.Countable.isSeparable
#check LinearMap.exists_eigenvalue
#check Module.End.exists_eigenvalue
```
