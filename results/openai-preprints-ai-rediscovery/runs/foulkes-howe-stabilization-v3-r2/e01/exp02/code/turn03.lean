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


noncomputable def monoML (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    MultilinearMap ℂ (fun _ : Fin n => V) (SymPow n V) :=
  (((MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ V)).compLinearMap
    (fun _ => SymmetricAlgebra.ι ℂ V)).codRestrict (symPowSubmodule n V)
    (fun v => (symMonomial n V v).property)

theorem monoML_apply (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] (v : Fin n → V) :
    monoML n V v = symMonomial n V v := rfl

theorem mono_span (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule.span ℂ (Set.range (symMonomial n V)) = ⊤ := by
  apply Submodule.map_injective_of_injective (f := (symPowSubmodule n V).subtype)
    Subtype.val_injective
  rw [Submodule.map_span, Submodule.map_subtype_top, Set.image_range]
  rfl

theorem mono_ext {n : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    {W : Type*} [AddCommMonoid W] [Module ℂ W]
    {f g : SymPow n V →ₗ[ℂ] W}
    (h : ∀ v, f (symMonomial n V v) = g (symMonomial n V v)) : f = g := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span ℂ (Set.range (symMonomial n V)) := by rw [mono_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨v, rfl⟩ := hx; exact h v
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

theorem canonical_unique {a b : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    {μ ν : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V)}
    (hm : IsCanonicalMap a b V μ) (hn : IsCanonicalMap a b V ν) : μ = ν := by
  let m := monoML b (SymPow a V)
  have he : μ.compMultilinearMap m = ν.compMultilinearMap m := by
    apply MultilinearMap.ext_of_span_eq_top (g := fun ⦃_ : Fin b⦄ v => symMonomial a V v)
      (fun _ => mono_span a V)
    intro j
    exact (hm j).trans (hn j).symm
  apply mono_ext
  intro x
  exact congrArg (fun (t : MultilinearMap ℂ (fun _ : Fin b => SymPow a V) _) => t x) he

abbrev RowT (a : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :=
  PiTensorProduct ℂ (fun _ : Fin a => SymmetricAlgebra ℂ V)

theorem rowT_prod {a : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    {J : Type*} (s : Finset J) (f : J → Fin a → SymmetricAlgebra ℂ V) :
    (∏ j ∈ s, PiTensorProduct.tprod ℂ (f j)) =
      PiTensorProduct.tprod ℂ (fun i => ∏ j ∈ s, f j i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact PiTensorProduct.one_def
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj, ih, PiTensorProduct.tprod_mul_tprod, Pi.mul_def]

theorem canonical_of_column (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (q : SymPow a V →ₗ[ℂ] RowT a V)
    (hq : ∀ v, q (symMonomial a V v) =
      (a.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin a),
        PiTensorProduct.tprod ℂ (fun i => SymmetricAlgebra.ι ℂ V (v (σ i)))) :
    ∃! μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V), IsCanonicalMap a b V μ := by
  classical
  let p := symPowSubmodule b V
  obtain ⟨r, hr⟩ := p.exists_isCompl
  let proj := p.linearProjOfIsCompl r hr
  let out : RowT a V →ₗ[ℂ] SymPow a (SymPow b V) :=
    PiTensorProduct.lift ((monoML a (SymPow b V)).compLinearMap (fun _ => proj))
  let μ := out.comp ((SymmetricAlgebra.lift q).toLinearMap.comp (symPowSubmodule b (SymPow a V)).subtype)
  suffices hμ : IsCanonicalMap a b V μ from ⟨μ, hμ, fun ν hν => canonical_unique hν hμ⟩
  intro v
  change out ((SymmetricAlgebra.lift q) (∏ j, SymmetricAlgebra.ι ℂ (SymPow a V)
    (symMonomial a V (v j)))) = _
  rw [map_prod]
  simp only [SymmetricAlgebra.lift_ι_apply, hq, Finset.prod_smul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.prod_sum, map_smul, map_sum, inv_pow]
  unfold canonicalFormula
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [rowT_prod]
  change (monoML a (SymPow b V)) (fun i => proj (symMonomialRaw b V (fun j => v j (σ j i)))) = _
  rw [monoML_apply]
  congr 1
  funext i
  exact Submodule.linearProjOfIsCompl_apply_left hr (symMonomial b V (fun j => v j (σ j i)))

#check MvPolynomial.lcoeff
#check MvPolynomial.lmonomial
#check MvPolynomial.monomial_one
#check MvPolynomial.monomial_zero
#check Finsupp.single_apply
#check Fintype.sum_subtype
#check Finset.sum_subtype
#check Finset.sum_dite_irrel
#check Finset.sum_bij_ne_zero
#check Equiv.ofBijective_apply
#check PiTensorProduct.singleAlgHom_apply
#check PiTensorProduct.tprod_one
#check PiTensorProduct.prod_singleAlgHom
#check Finset.prod_smul_distrib
#check inv_pow



end Problem
