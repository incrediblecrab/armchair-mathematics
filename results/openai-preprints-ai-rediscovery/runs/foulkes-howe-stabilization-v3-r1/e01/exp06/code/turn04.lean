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


theorem pure_powers_generate_monomial {n : ℕ} {V : Type u} [AddCommGroup V] [Module ℂ V]
    (p : Submodule ℂ (SymPow n V))
    (h : ∀ w : V, symMonomial n V (fun _ => w) ∈ p)
    (x : Fin n → V) : symMonomial n V x ∈ p := by
  classical
  let img (f : Fin n → Fin n) := Finset.univ.image f
  let val (f : Fin n → Fin n) := symMonomial n V (fun i => x (f i))
  let fiber (s : Finset (Fin n)) := ∑ f : Fin n → Fin n with img f = s, val f
  have total (s : Finset (Fin n)) :
      ∑ t ∈ s.powerset, fiber t = symMonomial n V (fun _ => ∑ j ∈ s, x j) := by
    let T := Fintype.piFinset (fun _ : Fin n => s)
    have hT (f : Fin n → Fin n) : f ∈ T ↔ img f ⊆ s := by
      simp [T, img, Fintype.mem_piFinset, Finset.image_subset_iff]
    have hf (t : Finset (Fin n)) (ht : t ∈ s.powerset) :
        fiber t = ∑ f ∈ T with img f = t, val f := by
      unfold fiber
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hT]
      exact ⟨fun he => ⟨he ▸ Finset.mem_powerset.mp ht, he⟩, And.right⟩
    calc
      _ = ∑ t ∈ s.powerset, ∑ f ∈ T with img f = t, val f :=
        Finset.sum_congr rfl hf
      _ = ∑ f ∈ T, val f := Finset.sum_fiberwise_of_maps_to
        (fun f hf => Finset.mem_powerset.mpr ((hT f).mp hf)) val
      _ = _ := by
        apply Subtype.ext
        simp only [Submodule.coe_sum]
        change (∑ f ∈ T, ∏ i : Fin n, SymmetricAlgebra.ι ℂ V (x (f i))) =
          ∏ _i : Fin n, SymmetricAlgebra.ι ℂ V (∑ j ∈ s, x j)
        simp only [map_sum]
        exact (Finset.prod_univ_sum (fun _ : Fin n => s)
          (fun _ j => SymmetricAlgebra.ι ℂ V (x j))).symm
  have hpart (s : Finset (Fin n)) : fiber s ∈ p := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have hsum : (∑ t ∈ s.powerset, fiber t) ∈ p := by rw [total]; exact h _
      have hrest : (∑ t ∈ s.powerset.erase s, fiber t) ∈ p := by
        apply p.sum_mem
        intro t ht
        obtain ⟨hne, ht⟩ := Finset.mem_erase.mp ht
        exact ih t (lt_of_le_of_ne (Finset.mem_powerset.mp ht) hne)
      rw [← Finset.sum_erase_add s.powerset fiber (show s ∈ s.powerset by simp)] at hsum
      simpa only [add_sub_cancel_left] using p.sub_mem hsum hrest
  let U := Finset.univ.filter (fun f : Fin n → Fin n => img f = Finset.univ)
  have heq (f : Fin n → Fin n) (hf : f ∈ U) : val f = symMonomial n V x := by
    have himg : img f = Finset.univ := (Finset.mem_filter.mp hf).2
    have hsurj : Function.Surjective f := by
      intro i
      have hi : i ∈ img f := by rw [himg]; simp
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact ⟨j, hj⟩
    let e := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hsurj)
    apply Subtype.ext
    exact e.prod_comp (fun j => SymmetricAlgebra.ι ℂ V (x j))
  have hid : (id : Fin n → Fin n) ∈ U := by simp [U, img]
  have hc : (U.card : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr ⟨id, hid⟩))
  have hall := hpart Finset.univ
  change (∑ f ∈ U, val f) ∈ p at hall
  rw [Finset.sum_congr rfl heq, Finset.sum_const] at hall
  have hscalar : (U.card : ℂ) • symMonomial n V x ∈ p := by
    simpa only [Nat.cast_smul_eq_nsmul] using hall
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using p.smul_mem (U.card : ℂ)⁻¹ hscalar

#check MultilinearMap.toLinearMap
#check MultilinearMap.toLinearMap_apply
#check Pi.basisFun
#check Module.Basis.constr
#check Module.Basis.constr_basis
#check LinearMap.range_comp_le_range
#check Submodule.mem_comap



end Problem
