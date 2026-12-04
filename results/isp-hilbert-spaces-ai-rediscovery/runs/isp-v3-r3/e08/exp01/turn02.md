```lean
section RiccatiGraph

variable {H M N : Type}
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup M] [NormedSpace ℂ M]
  [NormedAddCommGroup N] [NormedSpace ℂ N]

def riccatiGraph (e : H ≃L[ℂ] (M × N)) (X : M →L[ℂ] N) : Submodule ℂ H :=
  let Q := ContinuousLinearMap.snd ℂ M N - X.comp (ContinuousLinearMap.fst ℂ M N)
  (Q.comp e.toContinuousLinearMap).toLinearMap.ker

theorem mem_riccatiGraph (e : H ≃L[ℂ] (M × N)) (X : M →L[ℂ] N) (z : H) :
    z ∈ riccatiGraph e X ↔ (e z).2 = X (e z).1 := by
  change (e z).2 - X (e z).1 = 0 ↔ _
  exact sub_eq_zero

theorem riccatiGraph_invariant_iff
    (e : H ≃L[ℂ] (M × N)) (T : H →L[ℂ] H)
    (A : M →L[ℂ] M) (E : N →L[ℂ] M) (C : M →L[ℂ] N) (D : N →L[ℂ] N)
    (hT : ∀ z : H, e (T z) =
      (A (e z).1 + E (e z).2, C (e z).1 + D (e z).2)) (X : M →L[ℂ] N) :
    (∀ z ∈ riccatiGraph e X, T z ∈ riccatiGraph e X) ↔
      X.comp A - D.comp X = C - X.comp (E.comp X) := by
  have alg (a b c d : N) : a - b = c - d ↔ c + b = a + d := by
    constructor
    · intro h
      calc
        c + b = (c - d) + b + d := by abel
        _ = a + d := by rw [← h]; abel
    · intro h
      calc
        a - b = (a + d) - b - d := by abel
        _ = c - d := by rw [← h]; abel
  constructor
  · intro hi
    ext m
    let z := e.symm (m, X m)
    have he : e z = (m, X m) := e.apply_symm_apply _
    have hz : z ∈ riccatiGraph e X := (mem_riccatiGraph e X z).mpr (by rw [he])
    have ht := (mem_riccatiGraph e X (T z)).mp (hi z hz)
    rw [hT, he] at ht
    change X (A m) - D (X m) = C m - X (E (X m))
    apply (alg _ _ _ _).mpr
    change C m + D (X m) = X (A m + E (X m)) at ht
    simpa only [map_add] using ht
  · intro hX z hz
    have hz' := (mem_riccatiGraph e X z).mp hz
    apply (mem_riccatiGraph e X (T z)).mpr
    rw [hT]
    change C (e z).1 + D (e z).2 = X (A (e z).1 + E (e z).2)
    rw [hz', map_add]
    apply (alg _ _ _ _).mp
    exact congrArg (fun B : M →L[ℂ] N => B (e z).1) hX

theorem invariant_of_riccati_solution [Nontrivial M] [Nontrivial N]
    (e : H ≃L[ℂ] (M × N)) (T : H →L[ℂ] H)
    (A : M →L[ℂ] M) (E : N →L[ℂ] M) (C : M →L[ℂ] N) (D : N →L[ℂ] N)
    (hT : ∀ z : H, e (T z) =
      (A (e z).1 + E (e z).2, C (e z).1 + D (e z).2)) (X : M →L[ℂ] N)
    (hX : X.comp A - D.comp X = C - X.comp (E.comp X)) :
    ∃ K : Submodule ℂ H, IsClosed (K : Set H) ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧
      ∀ z ∈ K, T z ∈ K := by
  refine ⟨riccatiGraph e X, ?_, ?_, ?_, (riccatiGraph_invariant_iff e T A E C D hT X).mpr hX⟩
  · exact ((ContinuousLinearMap.snd ℂ M N -
      X.comp (ContinuousLinearMap.fst ℂ M N)).comp e.toContinuousLinearMap).isClosed_ker
  · obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have hz : e.symm (m, X m) ∈ riccatiGraph e X :=
      (mem_riccatiGraph e X _).mpr (by simp)
    intro he
    rw [he] at hz
    have hz0 : e.symm (m, X m) = 0 := by simpa using hz
    exact hm (by simpa using congrArg (fun w : H => (e w).1) hz0)
  · obtain ⟨n, hn⟩ := exists_ne (0 : N)
    intro he
    have hz : e.symm (0, n) ∈ riccatiGraph e X := by rw [he]; trivial
    exact hn (by simpa using (mem_riccatiGraph e X _).mp hz)

end RiccatiGraph

#check ContinuousLinearMap.compL
#check ContinuousLinearMap.opNorm_comp_le
#check ContinuousLinearMap.map_tsum
#check (by first | exact @Summable.tsum_fiberwise | exact () : _)
#check (by first | exact @Summable.tsum_prod | exact () : _)
#check (by first | exact @Summable.prod_mul | exact () : _)
#check (by first | exact @summable_prod_of_nonneg | exact () : _)
#check (by first | exact @summable_mul_of_summable_norm | exact () : _)
#check (by first | exact @ContractingWith.exists_fixedPoint | exact () : _)
#check (by first | exact @ContractingWith.fixedPoint_isFixedPt | exact () : _)
#check (by first | exact @ContractingWith.exists_fixedPoint' | exact () : _)
#check (by first | exact @LipschitzWith.of_dist_le_mul | exact () : _)
```
