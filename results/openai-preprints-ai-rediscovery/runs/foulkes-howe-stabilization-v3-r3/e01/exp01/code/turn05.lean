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


noncomputable section

theorem monomial_spans (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Submodule.span ℂ (Set.range (symMonomial n W)) = ⊤ := by
  apply Submodule.map_injective_of_injective (f := (symPowSubmodule n W).subtype)
    Subtype.val_injective
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  unfold symPowSubmodule
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact ⟨symMonomial n W v, ⟨v, rfl⟩, rfl⟩

def monomialML (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W] :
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
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hm] at hh
    exact ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  · intro h
    exact (Equiv.ofBijective f h).sum_comp (fun i => Finsupp.single i 1)

private theorem extract_squarefree {I A : Type*} [Fintype I] [DecidableEq I] [CommSemiring A]
    (x : I → I → A) :
    MvPolynomial.coeff (∑ i : I, Finsupp.single i 1)
      (∏ k : I, ∑ i : I, MvPolynomial.monomial (Finsupp.single i 1) (x k i)) =
      ∑ e : Equiv.Perm I, ∏ i, x (e i) i := by
  classical
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  simp_rw [product_monomials, MvPolynomial.coeff_monomial, exponents_match]
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (e : Equiv.Perm I) _ => (e.symm : I → I))
  · intro e _
    simp
  · intro e _ d _ h
    have hs : e.symm = d.symm := Equiv.ext (congrFun h)
    simpa using congrArg (fun t : Equiv.Perm I => t.symm) hs
  · intro f hf
    have hb : Function.Bijective f := (Finset.mem_filter.mp hf).2
    exact ⟨(Equiv.ofBijective f hb).symm, Finset.mem_univ _, rfl⟩
  · intro e _
    simpa using (Equiv.prod_comp e (fun k => x k (e.symm k)))

private def polarRow {n : ℕ} {W A : Type*} [AddCommGroup W] [Module ℂ W]
    [CommSemiring A] [Algebra ℂ A] (g : Fin n → W →ₗ[ℂ] A) : SymPow n W →ₗ[ℂ] A :=
  ((MvPolynomial.lcoeff A (∑ i : Fin n, Finsupp.single i 1)).restrictScalars ℂ).comp
    ((SymmetricAlgebra.lift (∑ i : Fin n,
      ((MvPolynomial.monomial (Finsupp.single i 1) (R := A)).restrictScalars ℂ).comp
        (g i))).toLinearMap.comp (symPowSubmodule n W).subtype)

private theorem polarRow_apply {n : ℕ} {W A : Type*} [AddCommGroup W] [Module ℂ W]
    [CommSemiring A] [Algebra ℂ A] (g : Fin n → W →ₗ[ℂ] A) (v : Fin n → W) :
    polarRow g (symMonomial n W v) = ∑ e : Equiv.Perm (Fin n), ∏ i, g i (v (e i)) := by
  classical
  simpa [polarRow, symMonomial, symMonomialRaw, map_prod, SymmetricAlgebra.lift_ι_apply,
    LinearMap.sum_apply] using (extract_squarefree (fun k i => g i (v k)))

private abbrev SlotAlg (a : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  PiTensorProduct ℂ (fun _ : Fin a => SymmetricAlgebra ℂ V)

private theorem single_product {a : ℕ} {A : Type*} [CommSemiring A] [Algebra ℂ A]
    (x : Fin a → A) :
    ∏ i : Fin a, (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin a => A) i) (x i) =
      PiTensorProduct.tprod ℂ x := by
  classical
  simp_rw [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
  rw [← PiTensorProduct.tprod_prod]
  congr 1
  funext i
  simp [Finset.prod_apply, Pi.mulSingle_apply]

theorem canonical_existsUnique (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] :
    ∃! μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
      IsCanonicalMap a b V μ := by
  classical
  let slot (i : Fin a) : V →ₗ[ℂ] SlotAlg a V :=
    (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin a => SymmetricAlgebra ℂ V)
      i).toLinearMap.comp (SymmetricAlgebra.ι ℂ V)
  let row := polarRow slot
  have hr (v : Fin a → V) : row (symMonomial a V v) =
      ∑ e : Equiv.Perm (Fin a), PiTensorProduct.tprod ℂ
        (fun i : Fin a => SymmetricAlgebra.ι ℂ V (v (e i))) := by
    rw [show row = polarRow slot from rfl, polarRow_apply]
    apply Finset.sum_congr rfl
    intro e _
    exact single_product _
  obtain ⟨q, hq⟩ := (symPowSubmodule b V).exists_isCompl
  let proj := (symPowSubmodule b V).projectionOnto q hq
  let extract : SlotAlg a V →ₗ[ℂ] SymPow a (SymPow b V) :=
    PiTensorProduct.lift ((monomialML a (SymPow b V)).compLinearMap (fun _ => proj))
  let act := SymmetricAlgebra.lift row
  let raw := extract.comp (act.toLinearMap.comp (symPowSubmodule b (SymPow a V)).subtype)
  let μ := ((a.factorial : ℂ) ^ b)⁻¹ • raw
  have hm : IsCanonicalMap a b V μ := by
    intro v
    apply congrArg (fun z : SymPow a (SymPow b V) => ((a.factorial : ℂ) ^ b)⁻¹ • z)
    change extract (act (∏ j : Fin b, SymmetricAlgebra.ι ℂ _ (symMonomial a V (v j)))) = _
    rw [map_prod]
    simp only [act, SymmetricAlgebra.lift_ι_apply, hr, Fintype.prod_sum,
      ← PiTensorProduct.tprod_prod, map_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [extract, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      Finset.prod_apply]
    apply congrArg (symMonomial a (SymPow b V))
    funext i
    exact Submodule.projectionOnto_apply_left hq (symMonomial b V (fun j => v j ((σ j) i)))
  exact ⟨μ, hm, fun ν hn => canonical_unique hn hm⟩

end



end Problem
