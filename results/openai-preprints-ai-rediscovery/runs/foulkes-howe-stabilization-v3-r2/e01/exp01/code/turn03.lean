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


#check Subspace.dualCoannihilator_dualAnnihilator_eq
#check Submodule.dualAnnihilator_bot
#check MvPolynomial.monomial
#check MvPolynomial.coeff_sum
#check MvPolynomial.lcoeff_apply
#check MvPolynomial.monomial_zero'
#check MvPolynomial.monomial_zero_zero
#check MvPolynomial.monomial_zero_one
#check Finset.sum_filter
#check Fintype.card_perm
#check LinearMap.smulRight
#check LinearMap.applyₗ
#check MultilinearMap.ext_of_span_eq_top
#check Submodule.span_induction
#check Equiv.symm_bijective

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
    simpa [re_deg, Finsupp.finsetSum_apply, Finsupp.single_apply, hh] using H
  · intro h
    exact (Equiv.ofBijective k h).sum_comp (fun j => Finsupp.single j (1 : ℕ))

private theorem re_prod_mono (a : ℕ) (s : Finset (Fin a)) (k : Fin a → Fin a)
    (d : Fin a → ℂ) :
    ∏ i ∈ s, (MvPolynomial.monomial (Finsupp.single (k i) 1)) (d i) =
    (MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (k i) 1)) (∏ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => simp only [Finset.prod_insert hj, Finset.sum_insert hj, ih,
      MvPolynomial.monomial_mul]

private theorem re_coeff (a : ℕ) (c : Fin a → Fin a → ℂ) :
    MvPolynomial.coeff (re_deg a id)
      (∏ i, ∑ j, (MvPolynomial.monomial (Finsupp.single j 1)) (c i j)) =
    ∑ τ : Equiv.Perm (Fin a), ∏ i, c (τ i) i := by
  classical
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  simp_rw [re_prod_mono, MvPolynomial.coeff_monomial]
  change (∑ k : Fin a → Fin a, if re_deg a k = re_deg a id then ∏ i, c i (k i) else 0) = _
  simp_rw [re_deg_iff]
  rw [← Finset.sum_filter]
  apply Finset.sum_bij'
    (fun k hk => (Equiv.ofBijective k (Finset.mem_filter.mp hk).2).symm)
    (fun τ _ => ⇑τ.symm)
  · simp
  · intro τ hτ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ.symm.bijective⟩
  · intro k hk
    rfl
  · intro τ hτ
    apply Equiv.symm_injective
    ext i
    rfl
  · intro k hk
    let e := Equiv.ofBijective k (Finset.mem_filter.mp hk).2
    simpa [e] using (e.prod_comp (fun j => c (e.symm j) j))

private noncomputable def re_pol (a : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (g : Fin a → W →ₗ[ℂ] ℂ) : SymmetricAlgebra ℂ W →ₗ[ℂ] ℂ :=
  ((a.factorial : ℂ)⁻¹) •
    (MvPolynomial.lcoeff ℂ (re_deg a id)).comp
      (SymmetricAlgebra.lift (∑ j, (g j).smulRight (MvPolynomial.X j))).toLinearMap

private theorem re_pol_mono (a : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (g : Fin a → W →ₗ[ℂ] ℂ) (z : Fin a → W) :
    re_pol a W g (symMonomialRaw a W z) =
    (a.factorial : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin a), ∏ i, g i (z (τ i)) := by
  classical
  unfold re_pol symMonomialRaw
  simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    map_prod, SymmetricAlgebra.lift_ι_apply, LinearMap.sum_apply, LinearMap.smulRight_apply]
  congr 1
  convert re_coeff a (fun i j => g j (z i)) using 1
  simp [Algebra.smul_def, MvPolynomial.X, MvPolynomial.C_mul_monomial]

private noncomputable def re_permForm (a : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (z : Fin a → W) : MultilinearMap ℂ (fun _ : Fin a => W →ₗ[ℂ] ℂ) ℂ :=
  (a.factorial : ℂ)⁻¹ • ∑ τ : Equiv.Perm (Fin a),
    (MultilinearMap.mkPiAlgebra ℂ (Fin a) ℂ).compLinearMap
      (fun i => Module.Dual.eval ℂ W (z (τ i)))

private theorem re_permForm_apply (a : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W]
    (z : Fin a → W) (g : Fin a → W →ₗ[ℂ] ℂ) :
    re_permForm a W z g = re_pol a W g (symMonomialRaw a W z) := by
  classical
  rw [re_pol_mono]
  simp [re_permForm, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]



end Problem
