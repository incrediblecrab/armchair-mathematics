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


private theorem canSpan (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Submodule.span ℂ (Set.range (symMonomial n V)) = ⊤ := by
  let Q := Submodule.span ℂ (Set.range (symMonomial n V))
  have h : symPowSubmodule n V ≤ Q.map (symPowSubmodule n V).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact ⟨symMonomial n V v, Submodule.subset_span ⟨v, rfl⟩, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨z, hz, he⟩ := h x.property
  exact (Subtype.ext he : z = x) ▸ hz

private noncomputable def canMonoML (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    MultilinearMap ℂ (fun _ : Fin n => V) (SymPow n V) :=
  (((MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ V)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ V)).codRestrict (symPowSubmodule n V)
      (fun v => (symMonomial n V v).property)

private theorem canExt {n : ℕ} {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] (f g : SymPow n V →ₗ[ℂ] E)
    (h : ∀ v, f (symMonomial n V v) = g (symMonomial n V v)) : f = g := by
  have H : Submodule.span ℂ (Set.range (symMonomial n V)) ≤ LinearMap.eqLocus f g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact h v
  rw [canSpan] at H
  exact LinearMap.ext fun x => H (Submodule.mem_top : x ∈ ⊤)

theorem canonical_unique {a b : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f g : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)}
    (hf : IsCanonicalMap a b V f) (hg : IsCanonicalMap a b V g) : f = g := by
  apply canExt
  let M := canMonoML b (SymPow a V)
  have he : f.compMultilinearMap M = g.compMultilinearMap M := by
    apply MultilinearMap.ext_of_span_eq_top (g := fun ⦃_ : Fin b⦄ => symMonomial a V)
      (fun _ => canSpan a V)
    intro v
    exact (hf v).trans (hg v).symm
  exact fun v => DFunLike.congr_fun he v

#check MultilinearMap.codRestrict
#check PiTensorProduct.singleAlgHom
#check PiTensorProduct.singleAlgHom_apply
#check PiTensorProduct.single
#check PiTensorProduct.tprod_update
#check PiTensorProduct.lift.tprod
#check PiTensorProduct.lift.tprod_apply
#check PiTensorProduct.lift_tprod
#check PiTensorProduct.tprod_prod
#check PiTensorProduct.prod_tprod
#check Equiv.Perm.sum_comp
#check Equiv.sum_comp
#check Fintype.sum_equiv
#check Fintype.sum_subtype
#check Fintype.sum_subtype_add_sum_subtype
#check Finite.injective_iff_surjective
#check Equiv.ofBijective
#check MvPolynomial.lcoeff_apply
#check MvPolynomial.monomial_mul
#check MvPolynomial.monomial_sum_one
#check MvPolynomial.prod_monomial
#check Finsupp.single_apply
#check Finset.prod_pi_mulSingle
#check Finset.univ_pi_univ
#check MultilinearMap.compLinearMap_apply
#check LinearMap.compMultilinearMap
#check Finset.prod_ite_eq
#check Finset.prod_ite_eq'
#check Equiv.prod_comp
#check Equiv.Perm.card_perm
#check Fintype.card_perm
#check Fintype.card_fun



end Problem
