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

theorem pureGenerators (n : ℕ) (W : Type u) [AddCommGroup W] [Module ℂ W]
    (p : Submodule ℂ (SymPow n W))
    (h : ∀ x : W, symMonomial n W (fun _ => x) ∈ p) : ∀ z, z ∈ p := by
  classical
  apply generators
  intro v
  let A := SymmetricAlgebra ℂ W
  let I := Fin n
  let Q := p.map (symPowSubmodule n W).subtype
  let support (g : I → I) := Finset.univ.image g
  let term (g : I → I) : A := ∏ i, SymmetricAlgebra.ι ℂ W (v (g i))
  let C (s : Finset I) := ∑ g : I → I with support g = s, term g
  have hall (s : Finset I) : ∑ t ∈ s.powerset, C t ∈ Q := by
    change (∑ t ∈ s.powerset, ∑ g : I → I with support g = t, term g) ∈ Q
    rw [Finset.sum_fiberwise_eq_sum_filter]
    have he : symMonomialRaw n W (fun _ => ∑ j ∈ s, v j) =
        ∑ g : I → I with support g ∈ s.powerset, term g := by
      unfold symMonomialRaw
      simp only [map_sum]
      have hsum : ∑ j ∈ s, SymmetricAlgebra.ι ℂ W (v j) =
          ∑ j : I, if j ∈ s then SymmetricAlgebra.ι ℂ W (v j) else 0 := by
        rw [← Finset.sum_filter]
        simp
      simp_rw [hsum]
      rw [Fintype.prod_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.prod_ite_zero]
      have hh : (∀ i ∈ (Finset.univ : Finset (Fin n)), g i ∈ s) ↔
          support g ∈ s.powerset := by simp [support, Finset.image_subset_iff]
      simp only [hh, term]
    rw [← he]
    exact ⟨symMonomial n W (fun _ => ∑ j ∈ s, v j), h _, rfl⟩
  have hC (s : Finset I) : C s ∈ Q := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have hs : s ∈ s.powerset := Finset.mem_powerset.mpr (by rfl)
      have hd : ∑ t ∈ s.powerset.erase s, C t ∈ Q := by
        apply Q.sum_mem
        intro t ht
        obtain ⟨hne, ht⟩ := Finset.mem_erase.mp ht
        exact ih t (lt_of_le_of_ne (Finset.mem_powerset.mp ht) hne)
      have hw := Q.sub_mem (hall s) hd
      rwa [← Finset.sum_erase_add _ _ hs, add_sub_cancel_left] at hw
  let U := (Finset.univ : Finset (I → I)).filter (fun g => support g = Finset.univ)
  have hc : U.card ≠ 0 := Finset.card_ne_zero.mpr ⟨id, by simp [U, support]⟩
  have hu (g : I → I) (hg : g ∈ U) : term g = symMonomialRaw n W v := by
    have hg' := (Finset.mem_filter.mp hg).2
    have sur : Function.Surjective g := by
      intro j
      have hj : j ∈ support g := hg' ▸ Finset.mem_univ j
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
      exact ⟨i, hi⟩
    exact (Equiv.ofBijective g (Finite.surjective_iff_bijective.mp sur)).prod_comp
      (fun i => SymmetricAlgebra.ι ℂ W (v i))
  have he : C Finset.univ = (U.card : ℂ) • symMonomialRaw n W v := by
    change ∑ g ∈ U, term g = _
    rw [Finset.sum_congr rfl hu, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hw := hC Finset.univ
  rw [he] at hw
  have hm := (Q.smul_mem_iff (show (U.card : ℂ) ≠ 0 by exact_mod_cast hc)).mp hw
  obtain ⟨x, hx, heq⟩ := hm
  exact (Subtype.ext heq : x = symMonomial n W v) ▸ hx

end Transfer



end Problem
