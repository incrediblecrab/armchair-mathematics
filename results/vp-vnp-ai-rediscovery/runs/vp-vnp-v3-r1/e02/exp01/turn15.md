```lean
noncomputable def familyBaseChange {k : Type} (L : Type) [Field k] [Field L]
    [Algebra k L] (f : Family k) : Family L where
  vars := f.vars
  fin := f.fin
  poly n := map (algebraMap k L) (f.poly n)

theorem familyBaseChange_self {k : Type} [Field k] (f : Family k) :
    familyBaseChange k f = f := by
  cases f
  simp [familyBaseChange] <;> funext n <;> apply MvPolynomial.ext <;>
    intro d <;> exact MvPolynomial.coeff_map _ _ _

section TransferConsequences

variable
  (desc : ∀ {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [IsAlgClosed L] (f : Family k), familyBaseChange K f ∈ VP K → familyBaseChange L f ∈ VP L)
  (asc : ∀ {k K : Type} [Field k] [Field K] [Algebra k K] {f : Family k},
    f ∈ VNP k → familyBaseChange K f ∈ VNP K)

include desc asc

theorem strict_extension_of_algClosed_of_transfer
    (k K : Type) [Field k] [Field K] [IsAlgClosed k] [Algebra k K]
    (h : VP k ⊂ VNP k) : VP K ⊂ VNP K := by
  refine ⟨vp_subset_vnp K, fun hc => h.2 ?_⟩
  intro f hf
  have hK := hc (asc (K := K) hf)
  simpa only [familyBaseChange_self] using desc (K := K) (L := k) f hK

theorem all_algClosed_strict_iff_prime_closures_of_transfer :
    (∀ (K : Type) [Field K] [IsAlgClosed K], VP K ⊂ VNP K) ↔
      (VP (AlgebraicClosure ℚ) ⊂ VNP (AlgebraicClosure ℚ)) ∧
      (∀ (p : ℕ) [Fact p.Prime],
        VP (AlgebraicClosure (ZMod p)) ⊂ VNP (AlgebraicClosure (ZMod p))) := by
  constructor
  · intro h
    exact ⟨h _, fun p _ => h _⟩
  · rintro ⟨h₀, hpos⟩ K _ _
    have liftStrict (k : Type) [Field k] [Algebra k K]
        (h : VP (AlgebraicClosure k) ⊂ VNP (AlgebraicClosure k)) : VP K ⊂ VNP K := by
      let φ : AlgebraicClosure k →ₐ[k] K := IsAlgClosed.lift
      let _ : Algebra (AlgebraicClosure k) K := φ.toRingHom.toAlgebra
      exact strict_extension_of_algClosed_of_transfer desc asc (AlgebraicClosure k) K h
    obtain ⟨p, hp⟩ := CharP.exists K
    let _ : CharP K p := hp
    rcases CharP.char_is_prime_or_zero K p with hprime | rfl
    · let _ : Fact p.Prime := ⟨hprime⟩
      let _ : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
      exact liftStrict (ZMod p) (hpos p)
    · let _ : CharZero K := (CharP.charP_zero_iff_charZero K).mp hp
      exact liftStrict ℚ h₀

end TransferConsequences

#check familyBaseChange_self
#check all_algClosed_strict_iff_prime_closures_of_transfer
```
