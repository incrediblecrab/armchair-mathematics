```lean
theorem totalDegree_map_coeff_le {R S V : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (q : MvPolynomial V R) : (map φ q).totalDegree ≤ q.totalDegree := by
  classical
  have hs : (map φ q).support ⊆ q.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, coeff_map] at hd
    rw [MvPolynomial.mem_support_iff]
    intro h
    exact hd (h ▸ map_zero φ)
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono hs

#check CharP.exists
#check CharP.char_is_prime_or_zero
#check CharP.ofCharZero
#check CharP.to_charZero
#check ringChar.spec

example (K : Type) [Field K] [CharP K 0] : CharZero K := by
  first | infer_instance | exact?

example (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] : Algebra (ZMod p) K := by
  infer_instance
```
