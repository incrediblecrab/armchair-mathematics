import Mathlib

universe u

namespace Problem

noncomputable def symMonomialRaw (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) : SymmetricAlgebra ℂ V :=
  ∏ i : Fin n, SymmetricAlgebra.ι ℂ V (v i)

noncomputable def symPowSubmodule (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (SymmetricAlgebra ℂ V) :=
  Submodule.span ℂ (Set.range (symMonomialRaw n V))

abbrev SymPow (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :=
  ↥(symPowSubmodule n V)

noncomputable def symMonomial (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin n → V) : SymPow n V :=
  ⟨symMonomialRaw n V v, Submodule.subset_span (Set.mem_range_self v)⟩

noncomputable def canonicalFormula (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (v : Fin b → Fin a → V) : SymPow a (SymPow b V) := by
  classical
  exact
    ((a.factorial : ℂ) ^ b)⁻¹ •
      ∑ σ : Fin b → Equiv.Perm (Fin a),
        symMonomial a (SymPow b V)
          (fun i => symMonomial b V (fun j => v j ((σ j) i)))

def IsCanonicalMap (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)) : Prop :=
  ∀ v : Fin b → Fin a → V,
    μ (symMonomial b (SymPow a V) (fun j => symMonomial a V (v j))) =
      canonicalFormula a b V v

def P : Prop :=
  ∃ k : ℕ, ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a b : ℕ),
    2 ≤ a → a ^ k + k ≤ b →
      ∃ μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
        IsCanonicalMap a b V μ ∧ Function.Surjective μ ∧
          ∀ ν : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
            IsCanonicalMap a b V ν → ν = μ


private theorem re_sep (W : Type*) [AddCommGroup W] [Module ℂ W]
    (x : SymmetricAlgebra ℂ W)
    (h : ∀ g : W →ₗ[ℂ] ℂ, SymmetricAlgebra.lift g x = 0) : x = 0 := by
  classical
  let e := SymmetricAlgebra.equivMvPolynomial (Module.Free.chooseBasis ℂ W)
  apply e.injective
  rw [map_zero]
  apply MvPolynomial.funext
  intro t
  let A := (MvPolynomial.aeval (R := ℂ) t).comp e.toAlgHom
  have H := h (SymmetricAlgebra.lift.symm A)
  rw [Equiv.apply_symm_apply] at H
  simpa [A, MvPolynomial.aeval_eq_eval] using H

private theorem re_finite (b : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : FiniteDimensional ℂ (SymPow b V) := by
  classical
  let I := LinearMap.range (SymmetricAlgebra.ι ℂ V)
  have hI : I.FG := I.fg_iff_finiteDimensional.mpr
    (LinearMap.finiteDimensional_range _)
  letI : FiniteDimensional ℂ ↥(I ^ b) :=
    (I ^ b).fg_iff_finiteDimensional.mp (hI.pow b)
  apply Submodule.finiteDimensional_of_le (S₂ := I ^ b)
  apply Submodule.span_le.mpr
  rintro _ ⟨v, rfl⟩
  have hp (s : Finset (Fin b)) :
      ∏ i ∈ s, SymmetricAlgebra.ι ℂ V (v i) ∈ I ^ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
      exact Submodule.mul_mem_mul (show SymmetricAlgebra.ι ℂ V (v i) ∈ I from ⟨_, rfl⟩) ih
  simpa [symMonomialRaw] using hp Finset.univ

private noncomputable def re_ev (b : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    (f : V →ₗ[ℂ] ℂ) : SymPow b V →ₗ[ℂ] ℂ :=
  (SymmetricAlgebra.lift f).toLinearMap.comp (symPowSubmodule b V).subtype

private theorem re_span (b : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] :
    Submodule.span ℂ (Set.range (re_ev b V)) = ⊤ := by
  classical
  letI := re_finite b V
  let S := Submodule.span ℂ (Set.range (re_ev b V))
  change S = ⊤
  have h : S.dualCoannihilator = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    apply Subtype.ext
    apply re_sep
    intro f
    have hf : re_ev b V f ∈ S := Submodule.subset_span (Set.mem_range_self f)
    first | exact hx _ hf | exact hx ⟨_, hf⟩ | exact?
  first
  | simpa using congrArg Submodule.dualAnnihilator h
  | exact?

private noncomputable def re_deg (a : ℕ) (k : Fin a → Fin a) : Fin a →₀ ℕ :=
  ∑ i, Finsupp.single (k i) 1

private theorem re_deg_iff (a : ℕ) (k : Fin a → Fin a) :
    re_deg a k = re_deg a id ↔ Function.Bijective k := by
  classical
  constructor
  · intro h
    apply Finite.surjective_iff_bijective.mp
    intro j
    by_contra hn
    have hh (i : Fin a) : k i ≠ j := fun hij => hn ⟨i, hij⟩
    have H := DFunLike.congr_fun h j
    simpa [re_deg, Finsupp.finset_sum_apply, Finsupp.single_apply, hh] using H
  · intro h
    exact (Equiv.ofBijective k h).sum_comp (fun j => Finsupp.single j (1 : ℕ))

#check MvPolynomial.lcoeff
#check MvPolynomial.monomial_mul
#check MvPolynomial.monomial_mul_monomial
#check MvPolynomial.C_mul_monomial
#check MvPolynomial.monomial_sum
#check Fintype.sum_equiv
#check Equiv.sum_comp
#check Equiv.prod_comp
#check Finset.sum_bij'
#check Equiv.subtypeEquiv
#check Equiv.ofBijective
#check Module.Dual.eval
#check Submodule.mem_dualCoannihilator
#check Subspace.dualAnnihilator_dualCoannihilator_eq
#check MultilinearMap.mkPiAlgebra_apply
#check LinearMap.pi



end Problem
