```lean
open scoped Polynomial

theorem poleDescent_surjective
    {k B R : Type*} [Field k] [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]
    (b : B →ₐ[k] R) (F : R) (pole : R → ℕ)
    (hconst : ∀ (r : R) (s : B), pole (r - b s) ≤ pole r)
    (hgrow : ∀ q : R, q ≠ 0 → pole q < pole (F * q))
    (hres : ∀ r : R, ∃ s : B, r - b s ∈ Ideal.span {F}) :
    Function.Surjective (Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)) := by
  let E := Polynomial.eval₂AlgHom b F (fun _ => Commute.all _ _)
  have lift : ∀ d : ℕ, ∀ r : R, pole r = d → ∃ p, E p = r := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro r hd
      obtain ⟨s, hs⟩ := hres r
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hs
      have hEC : E (Polynomial.C s) = b s := by simp [E, Polynomial.eval₂AlgHom_apply]
      by_cases hz : q = 0
      · rw [hz, mul_zero, sub_eq_zero] at hq
        exact ⟨_, hEC.trans hq.symm⟩
      have hlt : pole q < d := calc
        pole q < pole (F * q) := hgrow _ hz
        _ = pole (r - b s) := congrArg pole hq.symm
        _ ≤ pole r := hconst _ _
        _ = d := hd
      obtain ⟨p, hp⟩ := ih _ hlt q rfl
      have hEX : E Polynomial.X = F := by simp [E, Polynomial.eval₂AlgHom_apply]
      refine ⟨Polynomial.C s + Polynomial.X * p, ?_⟩
      rw [map_add, map_mul, hEC, hEX, hp, ← hq]
      abel
  exact fun r => lift _ r rfl

#check Polynomial.recOnHorner
#check Polynomial.induction_on
#check Polynomial.divX
#check Polynomial.X_mul_divX_add
#check Polynomial.natDegree_divX_lt
#check Polynomial.eval₂_at_apply
#check RingHom.injective_iff_ker_eq_bot
#check injective_iff_map_eq_zero
#check Polynomial.eval₂AlgHom_apply
#check MvPolynomial.finSuccEquiv
```
