```lean
open Set Topology

#check IsConstructible
#check IsConstructible.induction_on
#check IsConstructible.rec
#check IsLocallyClosed
#check IsGenericPoint
#check IsGenericPoint.mem_open_set_iff
#check PrimeSpectrum.genericPoint
#check PrimeSpectrum.closure_singleton

section
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
#find IsConstructible (PrimeSpectrum.comap _ '' _)
#find IsConstructible (Set.range (PrimeSpectrum.comap _))
#find _ → IsConstructible (_ '' _)
#check RingHom.FinitePresentation
#check PrimeSpectrum.basicOpen
#check PrimeSpectrum.isTopologicalBasis_basic_opens
end

#check RatFunc.intDegree_mul
#check RatFunc.intDegree_X
#check RatFunc.X_ne_zero
#check IsAlgClosed.exists_pow_nat_eq
#check IsAlgClosed.exists_aeval_eq_zero
```
