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


private theorem assembly_permanent_lift (a : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    {A : Type*} [CommRing A] [Algebra ℂ A] (g : Fin a → V →ₗ[ℂ] A) :
    ∃ l : SymPow a V →ₗ[ℂ] A, ∀ v : Fin a → V,
      l (symMonomial a V v) = ∑ σ : Equiv.Perm (Fin a), ∏ i, g i (v (σ i)) := by
  classical
  let r : (SymPow a V →ₗ[ℂ] A) →ₗ[ℂ] ((Fin a → V) → A) :=
    { toFun := fun l v => l (symMonomial a V v)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let Q := LinearMap.range r
  let supp (f : Fin a → Fin a) := Finset.univ.image f
  let H (T : Finset (Fin a)) (v : Fin a → V) :=
    ∑ f : Fin a → Fin a, if supp f = T then ∏ j, g (f j) (v j) else 0
  have hsupp (f : Fin a → Fin a) (T : Finset (Fin a)) :
      supp f ⊆ T ↔ ∀ i, f i ∈ T := by simp [supp, Finset.image_subset_iff]
  have hc (T : Finset (Fin a)) : (∑ S ∈ T.powerset, H S) ∈ Q := by
    let m : V →ₗ[ℂ] A := ∑ i ∈ T, g i
    let F : SymmetricAlgebra ℂ V →ₐ[ℂ] A := by
      first | exact SymmetricAlgebra.lift m | exact SymmetricAlgebra.lift ℂ m
    refine ⟨F.toLinearMap.comp (symPowSubmodule a V).subtype, ?_⟩
    funext v
    change F (∏ j, SymmetricAlgebra.ι ℂ V (v j)) = _
    rw [map_prod, Finset.sum_apply]
    have hF (x : V) : F (SymmetricAlgebra.ι ℂ V x) = ∑ i ∈ T, g i x := by simp [F, m]
    simp_rw [hF]
    let z (j i : Fin a) := if i ∈ T then g i (v j) else 0
    have hz (j : Fin a) : ∑ i ∈ T, g i (v j) = ∑ i, z j i := by
      simp [z, ← Finset.sum_filter]
    simp_rw [hz]
    rw [Fintype.prod_sum z]
    change _ = ∑ S ∈ T.powerset, ∑ f : Fin a → Fin a,
      if supp f = S then ∏ j, g (f j) (v j) else 0
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : supp f ⊆ T
    · simp [Finset.mem_powerset, h, z, (hsupp f T).mp h]
    · obtain ⟨i, hi⟩ : ∃ i, f i ∉ T := by simpa [hsupp] using h
      have hzero : (∏ j, z j (f j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [z, hi])
      simp [Finset.mem_powerset, h, hzero]
  have hH (T : Finset (Fin a)) : H T ∈ Q := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      have hrest : (∑ S ∈ T.powerset.erase T, H S) ∈ Q := by
        apply Q.sum_mem
        intro S hS
        obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp hS
        exact ih S (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hsub, hne⟩)
      have heq : H T = (∑ S ∈ T.powerset, H S) - ∑ S ∈ T.powerset.erase T, H S := by
        rw [← Finset.sum_erase_add _ H (show T ∈ T.powerset by simp)]
        abel
      exact heq.symm ▸ Q.sub_mem (hc T) hrest
  obtain ⟨l, hl⟩ := hH Finset.univ
  refine ⟨l, fun v => ?_⟩
  have hv := congrFun hl v
  change l (symMonomial a V v) = H Finset.univ v at hv
  rw [hv]
  let F := Finset.univ.filter (fun f : Fin a → Fin a => supp f = Finset.univ)
  have good (f : Fin a → Fin a) : f ∈ F ↔ Function.Bijective f := by
    rw [← Finite.surjective_iff_bijective]
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h j
      have hj : j ∈ supp f := h ▸ Finset.mem_univ j
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp hj
      exact ⟨i, he⟩
    · intro h
      apply Finset.eq_univ_of_forall
      intro j
      obtain ⟨i, rfl⟩ := h j
      exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  unfold H
  rw [← Finset.sum_filter]
  change (∑ f ∈ F, ∏ j, g (f j) (v j)) = _
  apply Finset.sum_bij' (fun f hf => (Equiv.ofBijective f ((good f).mp hf)).symm)
    (fun (σ : Equiv.Perm (Fin a)) _ => ⇑σ.symm)
  · intros; apply Finset.mem_univ
  · intro σ _; exact (good _).mpr σ.symm.bijective
  · intros; rfl
  · intro σ _
    apply Equiv.symm_injective
    apply Equiv.ext
    intro i
    rfl
  · intro f hf
    let e := Equiv.ofBijective f ((good f).mp hf)
    simpa [e] using e.prod_comp (fun i => g i (v (e.symm i)))

#check PiTensorProduct.tprod
#check PiTensorProduct.lift
#check PiTensorProduct.tmul_mul_tmul
#check PiTensorProduct.tprod_mul_tprod
#check PiTensorProduct.singleAlgHom
#check PiTensorProduct.includeRight
#check PiTensorProduct.algebra
#check PiTensorProduct.commSemiring
#check PiTensorProduct.commRing
#check PiTensorProduct.tprod_one
#check PiTensorProduct.single
#check LinearMap.exists_leftInverse_of_injective
#check LinearMap.leftInverse
#check SymmetricAlgebra.lift
#check Equiv.Perm.mulRight
#check Equiv.mulRight



end Problem
