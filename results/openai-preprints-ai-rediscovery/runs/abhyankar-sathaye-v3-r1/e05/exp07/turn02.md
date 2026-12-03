```lean
open scoped Polynomial

theorem onePlaceLift_surjective
    {k B R K : Type*} [Field k] [CommRing B] [Algebra k B]
    [CommRing R] [Algebra k R] [Field K] [Algebra k K]
    (b : B →ₐ[k] R) (F : R) (θ : R →ₐ[k] K[X])
    (hinj : Function.Injective θ) (hX : θ F = Polynomial.X)
    (hc : ∀ s : B, (θ (b s)).natDegree = 0)
    (hres : ∀ r : R, ∃ s : B, r - b s ∈ Ideal.span {F}) :
    Function.Surjective (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)) := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  change Function.Surjective E
  have lift : ∀ d : ℕ, ∀ r : R, (θ r).natDegree = d → ∃ p, E p = r := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro r hd
      obtain ⟨s, hs⟩ := hres r
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hs
      have hEC : E (Polynomial.C s) = b s := by simp [E]
      by_cases h0 : q = 0
      · rw [h0, mul_zero, sub_eq_zero] at hq
        exact ⟨Polynomial.C s, hEC.trans hq.symm⟩
      have hθq : θ q ≠ 0 := fun h => h0 (hinj (h.trans (map_zero θ).symm))
      have heq : θ r - θ (b s) = Polynomial.X * θ q := by
        simpa only [map_sub, map_mul, hX] using congrArg θ hq
      have hbound := Polynomial.natDegree_sub_le (θ r) (θ (b s))
      rw [heq, Polynomial.natDegree_X_mul hθq, hc, Nat.max_zero, hd] at hbound
      obtain ⟨p, hp⟩ := ih _ (by omega : (θ q).natDegree < d) q rfl
      have hEX : E Polynomial.X = F := by simp [E]
      refine ⟨Polynomial.C s + Polynomial.X * p, ?_⟩
      rw [map_add, map_mul, hEC, hEX, hp, ← hq]
      abel
  exact fun r => lift _ r rfl

#check Polynomial.algHom_ext'
#check Polynomial.ringHom_ext
#check Polynomial.eval₂AlgHom_apply
#check Polynomial.mapAlgHom_apply
#check Polynomial.map_C
#check Polynomial.map_X
#check AlgHom.comp_apply
#check AlgEquiv.ofBijective_apply
#check Ideal.Quotient.mkₐ
#check MvPolynomial.aeval_X
```
