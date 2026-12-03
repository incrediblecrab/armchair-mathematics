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


namespace Transfer

universe v

theorem generators (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W]
    (p : Submodule ℂ (SymPow n W)) (h : ∀ t, symMonomial n W t ∈ p) :
    ∀ z, z ∈ p := by
  have H : symPowSubmodule n W ≤ p.map (symPowSubmodule n W).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    exact ⟨symMonomial n W t, h t, rfl⟩
  intro z
  obtain ⟨x, hx, he⟩ := H z.property
  exact (Subtype.ext he : x = z) ▸ hx

noncomputable def monoML (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W] :
    MultilinearMap ℂ (fun _ : Fin n => W) (SymPow n W) :=
  (((MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ W)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ W))).codRestrict (symPowSubmodule n W)
      (fun t => (symMonomial n W t).property)

theorem monoML_apply (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W]
    (t : Fin n → W) : monoML n W t = symMonomial n W t := rfl

noncomputable def induced (n : ℕ) {W : Type u} {Z : Type v}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z] (f : W →ₗ[ℂ] Z) :
    SymPow n W →ₗ[ℂ] SymPow n Z := by
  let F := SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ Z).comp f)
  have H : symPowSubmodule n W ≤ (symPowSubmodule n Z).comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    change F (∏ i, SymmetricAlgebra.ι ℂ W (t i)) ∈ symPowSubmodule n Z
    simpa [F, map_prod] using (symMonomial n Z (fun i => f (t i))).property
  exact ((F.toLinearMap).domRestrict (symPowSubmodule n W)).codRestrict
    (symPowSubmodule n Z) (fun x => H x.property)

@[simp] theorem induced_mono (n : ℕ) {W : Type u} {Z : Type v}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z] (f : W →ₗ[ℂ] Z)
    (t : Fin n → W) :
    induced n f (symMonomial n W t) = symMonomial n Z (fun i => f (t i)) := by
  apply Subtype.ext
  change (SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ Z).comp f))
    (∏ i, SymmetricAlgebra.ι ℂ W (t i)) = ∏ i, SymmetricAlgebra.ι ℂ Z (f (t i))
  simp

end Transfer

#check MultilinearMap.toLinearMap
#check MultilinearMap.toLinearMap_apply
#check MultilinearMap.map_sum
#check LinearMap.eqLocus
#check LinearMap.mem_eqLocus
#check Finset.sum_filter
#check Finset.sum_fiberwise_eq_sum_filter
#check Finset.sum_eq_single
#check Finset.sum_subset
#check Finset.filter_subset
#check Finset.ssubset_of_subset_of_ne
#check Finset.sum_ite_irrel
#check Finset.prod_const
#check Equiv.prod_comp
#check Finset.image_eq_univ
#check Finset.sum_nsmul
#check Submodule.smul_mem_iff
#check Submodule.smul_mem_iff_of_isUnit



end Problem
