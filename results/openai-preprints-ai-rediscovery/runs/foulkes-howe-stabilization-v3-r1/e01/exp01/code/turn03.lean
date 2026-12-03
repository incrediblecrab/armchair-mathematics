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
      (fun v => (symMonomial n V v).property))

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

private abbrev CA (V : Type*) [AddCommGroup V] [Module ℂ V] := SymmetricAlgebra ℂ V
private abbrev CT (a : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  PiTensorProduct ℂ (fun _ : Fin a => CA V)

private noncomputable def killConst (V : Type*) [AddCommGroup V] [Module ℂ V] :
    CA V →ₗ[ℂ] CA V :=
  LinearMap.id - (SymmetricAlgebra.lift (0 : V →ₗ[ℂ] CA V)).toLinearMap

private theorem kill_one (V : Type*) [AddCommGroup V] [Module ℂ V] :
    killConst V 1 = 0 := by simp [killConst]

private theorem kill_gen {V : Type*} [AddCommGroup V] [Module ℂ V] (x : V) :
    killConst V (SymmetricAlgebra.ι ℂ V x) = SymmetricAlgebra.ι ℂ V x := by
  simp [killConst, SymmetricAlgebra.lift_ι_apply]

private noncomputable def rowDiag (a : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    CA V →ₐ[ℂ] CT a V :=
  SymmetricAlgebra.lift (∑ i : Fin a,
    (PiTensorProduct.singleAlgHom (R := ℂ) (A := fun _ : Fin a => CA V) i).toLinearMap.comp
      (SymmetricAlgebra.ι ℂ V))

private noncomputable def rowFun {a : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : Fin a → V) (f : Fin a → Fin a) : Fin a → CA V :=
  ∏ j : Fin a, (MonoidHom.mulSingle (fun _ : Fin a => CA V) (f j))
    (SymmetricAlgebra.ι ℂ V (v j))

private theorem diag_mono {a : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : Fin a → V) :
    rowDiag a V (symMonomialRaw a V v) =
      ∑ f : Fin a → Fin a, PiTensorProduct.tprod ℂ (rowFun v f) := by
  classical
  simp only [rowDiag, symMonomialRaw, map_prod, SymmetricAlgebra.lift_ι_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    PiTensorProduct.singleAlgHom_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro f _
  exact (PiTensorProduct.tprod_prod (R := ℂ) Finset.univ _).symm

#check MonoidHom.mulSingle_apply
#check Pi.mulSingle_eq_same
#check Pi.mulSingle_eq_of_ne
#check Pi.mulSingle_apply
#check Finset.prod_apply
#check Finset.prod_apply'
#check PiTensorProduct.map_tprod
#check MultilinearMap.map_coord_zero
#check MultilinearMap.map_coord_zero_of_eq
#check Fintype.piFinset_univ
#check Fintype.sum_subtype_add_sum_subtype
#check Finset.sum_eq_zero
#check Finset.smul_prod
#check Finset.prod_smul
#check Finset.prod_smul_distrib
#check Finset.prod_const_smul
#check Finset.mul_prod_erase
#check Finset.smul_sum
#check Finset.prod_mul_distrib
#check Algebra.smul_def



end Problem
