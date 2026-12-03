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


open scoped TensorProduct

theorem bp_row_map {a : ℕ} {V A : Type u} [AddCommGroup V] [Module ℂ V]
    [CommRing A] [Algebra ℂ A] (φ : Fin a → V →ₗ[ℂ] A) :
    ∃ L : SymPow a V →ₗ[ℂ] A, ∀ x : Fin a → V,
      L (symMonomial a V x) = ∑ σ : Equiv.Perm (Fin a), ∏ i, φ i (x (σ i)) := by
  classical
  let img (f : Fin a → Fin a) := Finset.univ.image f
  let val (x : Fin a → V) (f : Fin a → Fin a) := ∏ j, φ (f j) (x j)
  let fiber (s : Finset (Fin a)) (x : Fin a → V) :=
    ∑ f : Fin a → Fin a with img f = s, val x f
  let base (s : Finset (Fin a)) : SymPow a V →ₗ[ℂ] A :=
    (SymmetricAlgebra.lift (∑ i ∈ s, φ i)).toLinearMap.comp (symPowSubmodule a V).subtype
  have total (s : Finset (Fin a)) (x : Fin a → V) :
      ∑ t ∈ s.powerset, fiber t x = base s (symMonomial a V x) := by
    let T := Fintype.piFinset (fun _ : Fin a => s)
    have hT (f : Fin a → Fin a) : f ∈ T ↔ img f ⊆ s := by
      simp [T, img, Fintype.mem_piFinset, Finset.image_subset_iff]
    have hf (t : Finset (Fin a)) (ht : t ∈ s.powerset) :
        fiber t x = ∑ f ∈ T with img f = t, val x f := by
      unfold fiber
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT]
      exact ⟨fun he => ⟨he ▸ Finset.mem_powerset.mp ht, he⟩, And.right⟩
    calc
      _ = ∑ t ∈ s.powerset, ∑ f ∈ T with img f = t, val x f := Finset.sum_congr rfl hf
      _ = ∑ f ∈ T, val x f := Finset.sum_fiberwise_of_maps_to
        (fun f hf => Finset.mem_powerset.mpr ((hT f).mp hf)) (val x)
      _ = _ := by
        change _ = (SymmetricAlgebra.lift (∑ i ∈ s, φ i)) (∏ j, SymmetricAlgebra.ι ℂ V (x j))
        simp only [map_prod, SymmetricAlgebra.lift_ι_apply, LinearMap.sum_apply]
        exact (Finset.prod_univ_sum (fun _ : Fin a => s) (fun j i => φ i (x j))).symm
  have part (s : Finset (Fin a)) :
      ∃ L : SymPow a V →ₗ[ℂ] A, ∀ x, L (symMonomial a V x) = fiber s x := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      let F (t : Finset (Fin a)) : SymPow a V →ₗ[ℂ] A :=
        if ht : t ⊂ s then (ih t ht).choose else 0
      refine ⟨base s - ∑ t ∈ s.powerset.erase s, F t, ?_⟩
      intro x
      have hh : ∑ t ∈ s.powerset.erase s, F t (symMonomial a V x) =
          ∑ t ∈ s.powerset.erase s, fiber t x := by
        apply Finset.sum_congr rfl
        intro t ht
        obtain ⟨hne, ht⟩ := Finset.mem_erase.mp ht
        have hlt : t ⊂ s := lt_of_le_of_ne (Finset.mem_powerset.mp ht) hne
        simpa only [F, dif_pos hlt] using (ih t hlt).choose_spec x
      simp only [LinearMap.sub_apply, LinearMap.sum_apply, hh, ← total]
      rw [← Finset.sum_erase_add s.powerset (fun t => fiber t x) (show s ∈ s.powerset by simp)]
      abel
  obtain ⟨L, hL⟩ := part Finset.univ
  refine ⟨L, fun x => ?_⟩
  rw [hL]
  symm
  unfold fiber
  apply Finset.sum_bij (fun (σ : Equiv.Perm (Fin a)) _ => (σ.symm : Fin a → Fin a))
  · intro σ _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Finset.eq_univ_of_forall (fun i => ?_)⟩
    exact Finset.mem_image.mpr ⟨σ i, Finset.mem_univ _, σ.symm_apply_apply i⟩
  · intro σ _ τ _ h
    have e : σ.symm = τ.symm := DFunLike.ext' h
    simpa using congrArg (fun π : Equiv.Perm (Fin a) => π.symm) e
  · intro f hf
    have himg := (Finset.mem_filter.mp hf).2
    have hsurj : Function.Surjective f := by
      intro i
      have hi : i ∈ img f := by rw [himg]; simp
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact ⟨j, hj⟩
    let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)
    exact ⟨e.symm, Finset.mem_univ _, rfl⟩
  · intro σ _
    change (∏ i, φ i (x (σ i))) = ∏ j, φ (σ.symm j) (x j)
    simpa only [Equiv.symm_apply_apply] using
      (Equiv.prod_comp σ (fun j => φ (σ.symm j) (x j)))

theorem bp_canonical_from_decoder {a b : ℕ} {V A : Type u} [AddCommGroup V] [Module ℂ V]
    [CommRing A] [Algebra ℂ A] (φ : Fin a → V →ₗ[ℂ] A)
    (D : A →ₗ[ℂ] SymPow a (SymPow b V))
    (hD : ∀ x : Fin a → Fin b → V, D (∏ i, ∏ j, φ i (x i j)) =
      symMonomial a (SymPow b V) (fun i => symMonomial b V (x i))) :
    ∃ μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V), IsCanonicalMap a b V μ := by
  classical
  obtain ⟨L, hL⟩ := bp_row_map φ
  let G := SymmetricAlgebra.lift L
  let H := D.comp (G.toLinearMap.comp (symPowSubmodule b (SymPow a V)).subtype)
  refine ⟨((a.factorial : ℂ) ^ b)⁻¹ • H, ?_⟩
  intro x
  change ((a.factorial : ℂ) ^ b)⁻¹ •
    D (G (∏ j, SymmetricAlgebra.ι ℂ _ (symMonomial a V (x j)))) = _
  unfold canonicalFormula
  congr 1
  simp only [G, map_prod, SymmetricAlgebra.lift_ι_apply, hL, Fintype.prod_sum, map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_comm]
  exact hD (fun i j => x j (σ j i))

theorem bp_product_decoder (B C : Type u) [CommRing B] [CommRing C] [Algebra ℂ B] [Algebra ℂ C]
    (p : B →ₗ[ℂ] C) (n : ℕ) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra ℂ A) (g : Fin n → B →ₐ[ℂ] A)
      (D : A →ₗ[ℂ] C), ∀ x : Fin n → B, D (∏ i, g i (x i)) = ∏ i, p (x i) := by
  classical
  induction n with
  | zero =>
    exact ⟨C, inferInstance, inferInstance, Fin.elim0, LinearMap.id, by simp⟩
  | succ n ih =>
    obtain ⟨A, iA, iAlg, g, D, hD⟩ := ih
    let l : B →ₐ[ℂ] B ⊗[ℂ] A := Algebra.TensorProduct.includeLeft
    let r : A →ₐ[ℂ] B ⊗[ℂ] A := Algebra.TensorProduct.includeRight
    refine ⟨B ⊗[ℂ] A, inferInstance, inferInstance, Fin.cons l (fun i => r.comp (g i)),
      (LinearMap.mul' ℂ C).comp (TensorProduct.map p D), ?_⟩
    intro x
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i => p (x i))]
    simp only [Fin.cons_zero, Fin.cons_succ, AlgHom.comp_apply, ← map_prod]
    change (LinearMap.mul' ℂ C) ((TensorProduct.map p D) ((x 0 ⊗ₜ[ℂ] (1 : A)) *
      ((1 : B) ⊗ₜ[ℂ] (∏ i, g i (x i.succ))))) = _
    simp [Algebra.TensorProduct.tmul_mul_tmul, hD]

theorem bp_retraction {E : Type u} [AddCommGroup E] [Module ℂ E] (s : Submodule ℂ E) :
    ∃ p : E →ₗ[ℂ] s, ∀ x : s, p x = x := by
  obtain ⟨q, hq⟩ := s.exists_isCompl
  exact ⟨s.linearProjOfIsCompl q hq, fun x => by simp⟩

theorem bp_canonical_exists (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    ∃ μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V), IsCanonicalMap a b V μ := by
  classical
  obtain ⟨p, hp⟩ := bp_retraction (symPowSubmodule b V)
  obtain ⟨q, hq⟩ := bp_retraction (symPowSubmodule a (SymPow b V))
  let I := SymmetricAlgebra.ι ℂ (SymPow b V)
  obtain ⟨A, iA, iAlg, g, D, hD⟩ := bp_product_decoder _ _ (I.comp p) a
  apply bp_canonical_from_decoder (fun i => (g i).toLinearMap.comp (SymmetricAlgebra.ι ℂ V))
    (q.comp D)
  intro x
  change q (D (∏ i, ∏ j, g i (SymmetricAlgebra.ι ℂ V (x i j)))) = _
  simp only [← map_prod]
  rw [hD]
  change q (∏ i, I (p (symMonomialRaw b V (x i)))) = _
  have hx (i : Fin a) : p (symMonomialRaw b V (x i)) = symMonomial b V (x i) :=
    hp (symMonomial b V (x i))
  simp only [hx]
  exact hq (symMonomial a (SymPow b V) (fun i => symMonomial b V (x i)))

#check LinearMap.exists_leftInverse_of_injective
#check Submodule.linearProjOfIsCompl_apply_left
#check TensorProduct.map_tmul
#check LinearMap.mul'_apply
#check Algebra.TensorProduct.tmul_mul_tmul



end Problem
