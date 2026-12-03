```lean
open scoped EuclideanGeometry

#check Congruent
#check Congruent.dist_eq
#check Congruent.exists_affineIsometryEquiv
#check AffineIsometryEquiv
#check LinearIsometry.extend
#check LinearIsometryEquiv.ofEqFinrank
#check LinearIsometryEquiv.ofFinrankEq
#check Basis.constr
#check OrthonormalBasis.equiv

example {ι : Type} {k : ℕ} (p q : ι → EuclideanSpace ℝ (Fin k))
    (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) :
    ∃ F : EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin k),
      ∀ i, F (p i) = q i := by
  exact?
```
