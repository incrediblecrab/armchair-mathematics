```lean
section
variable (k E : Type) [Field k] [Field E] [Algebra k E] [Algebra.FiniteType k E]

#synth IsJacobsonRing k
#find Module.Finite k E
#find Algebra.IsIntegral k E
#find Algebra.IsAlgebraic k E

set_option maxHeartbeats 800000 in
example : Module.Finite k E := by
  first | infer_instance | exact?

end
```
