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


theorem monomial_spans (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Submodule.span ℂ (Set.range (symMonomial n W)) = ⊤ := by
  apply Submodule.map_injective_of_injective (f := (symPowSubmodule n W).subtype)
    Subtype.val_injective
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, Set.image_range]
  rfl

noncomputable def monomialML (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W] :
    MultilinearMap ℂ (fun _ : Fin n => W) (SymPow n W) :=
  ((MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ W)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ W)).codRestrict (symPowSubmodule n W)
      (fun v => (symMonomial n W v).property)

theorem canonical_unique {a b : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    {μ ν : SymPow b (SymPow a W) →ₗ[ℂ] SymPow a (SymPow b W)}
    (hm : IsCanonicalMap a b W μ) (hn : IsCanonicalMap a b W ν) : μ = ν := by
  have he : μ.compMultilinearMap (monomialML b (SymPow a W)) =
      ν.compMultilinearMap (monomialML b (SymPow a W)) := by
    apply MultilinearMap.ext_of_span_eq_top (γ := fun _ : Fin b => Fin a → W)
      (g := fun ⦃_⦄ => symMonomial a W) (fun _ => monomial_spans a W)
    intro v
    exact (hm v).trans (hn v).symm
  apply LinearMap.ext_on (monomial_spans b (SymPow a W))
  rintro _ ⟨x, rfl⟩
  exact DFunLike.congr_fun he x

private theorem product_monomials {I K A : Type*} [CommSemiring A] (s : Finset I)
    (d : I → K →₀ ℕ) (c : I → A) :
    ∏ i ∈ s, MvPolynomial.monomial (d i) (c i) =
      MvPolynomial.monomial (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert i s hi ih => simp [hi, ih, MvPolynomial.monomial_mul]

private theorem exponents_match {I : Type*} [Fintype I] (f : I → I) :
    (∑ i, Finsupp.single (f i) 1 : I →₀ ℕ) = ∑ i : I, Finsupp.single i 1 ↔
      Function.Bijective f := by
  classical
  constructor
  · intro h
    have hs : Function.Surjective f := by
      intro j
      by_contra! hm
      have hh := DFunLike.congr_fun h j
      simp [Finsupp.finset_sum_apply, Finsupp.single_apply, hm] at hh
    exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  · intro h
    exact (Equiv.ofBijective f h).sum_comp (fun i => Finsupp.single i 1)

#check Fintype.sum_subtype
#check Finset.sum_bij
#check Finset.sum_filter
#check Finset.prod_univ_sum
#check Fintype.piFinset_univ
#check MvPolynomial.lcoeff_apply
#check MvPolynomial.monomial_add
#check MvPolynomial.coeff_sum
#check MvPolynomial.monomial_zero'
#check PiTensorProduct.tprod_eq_prod_singleAlgHom
#check PiTensorProduct.tprodMonoidHom
#check PiTensorProduct.tprod_prod
#check MonoidHom.mulSingle_apply
#check Pi.mulSingle_apply
#check Pi.mulSingle_apply_same
#check Finset.prod_mulSingle
#check Equiv.prod_comp
#check Fintype.prod_sum
#check Module.End
#check Submodule.projectionOnto_apply_left
#check MvPolynomial.CAlgHom
#check Algebra.linearMap
#check LinearMap.mulLeft
#check LinearMap.smul_apply
#check MvPolynomial.monomial
#check MvPolynomial.monomial_smul
#check Finset.smul_prod
#check Finset.prod_smul



end Problem
