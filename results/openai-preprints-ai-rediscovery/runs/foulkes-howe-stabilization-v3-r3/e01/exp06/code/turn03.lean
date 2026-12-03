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


theorem blueprint_monomials_span (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Submodule.span ℂ (Set.range (symMonomial n V)) = ⊤ := by
  apply top_unique
  rintro ⟨x, hx⟩ hxTop
  clear hxTop
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    exact Submodule.subset_span ⟨v, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ c hx

noncomputable def blueprint_monomialML (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    MultilinearMap ℂ (fun _ : Fin n => V) (SymPow n V) := by
  classical
  let F : MultilinearMap ℂ (fun _ : Fin n => V) (SymmetricAlgebra ℂ V) :=
    (MultilinearMap.mkPiAlgebra ℂ (Fin n) (SymmetricAlgebra ℂ V)).compLinearMap
      (fun _ => SymmetricAlgebra.ι ℂ V)
  exact {
    toFun := symMonomial n V
    map_update_add' := by intros; apply Subtype.ext; apply F.map_update_add
    map_update_smul' := by intros; apply Subtype.ext; apply F.map_update_smul
  }

theorem blueprint_ml_ext {ι W T : Type*} [Fintype ι]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]
    (F G : MultilinearMap ℂ (fun _ : ι => W) T)
    (s : Set W) (hs : Submodule.span ℂ s = ⊤)
    (h : ∀ w : ι → W, (∀ i, w i ∈ s) → F w = G w) :
    ∀ w, F w = G w := by
  classical
  have H (t : Finset ι) : ∀ w : ι → W, (∀ i, i ∉ t → w i ∈ s) → F w = G w := by
    induction t using Finset.induction_on with
    | empty =>
      intro w hw
      exact h w fun i => hw i (by simp)
    | @insert i t hi ih =>
      intro w hw
      have extend (x : W) (hx : x ∈ Submodule.span ℂ s) :
          F (Function.update w i x) = G (Function.update w i x) := by
        induction hx using Submodule.span_induction with
        | mem y hy =>
          apply ih
          intro j hj
          by_cases he : j = i
          · subst j
            simpa using hy
          · simpa [Function.update_of_ne he] using hw j (by simp [he, hj])
        | zero => simp
        | add x y _ _ hx hy => simp only [F.map_update_add, G.map_update_add, hx, hy]
        | smul c x _ hx => simp only [F.map_update_smul, G.map_update_smul, hx]
      have hwi : w i ∈ Submodule.span ℂ s := by rw [hs]; trivial
      simpa using extend (w i) hwi
  exact fun w => H Finset.univ w (by simp)

theorem blueprint_canonical_unique (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ ν : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) (hν : IsCanonicalMap a b V ν) : μ = ν := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span ℂ (Set.range (symMonomial b (SymPow a V))) := by
    rw [blueprint_monomials_span]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    apply blueprint_ml_ext (μ.compMultilinearMap (blueprint_monomialML b (SymPow a V)))
      (ν.compMultilinearMap (blueprint_monomialML b (SymPow a V)))
      (Set.range (symMonomial a V)) (blueprint_monomials_span a V) ?_ w
    intro v hv
    choose z hz using hv
    change μ (symMonomial b (SymPow a V) v) = ν (symMonomial b (SymPow a V) v)
    rw [← (funext hz : (fun i => symMonomial a V (z i)) = v)]
    exact (hμ z).trans (hν z).symm
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, hx]

theorem blueprint_split_power_mem_range (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
    (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))
    (hμ : IsCanonicalMap a b V μ) (w : Fin b → V) :
    symMonomial a (SymPow b V) (fun _ => symMonomial b V w) ∈ LinearMap.range μ := by
  classical
  refine ⟨symMonomial b (SymPow a V) (fun j => symMonomial a V (fun _ => w j)), ?_⟩
  rw [hμ (fun j _ => w j)]
  simp [canonicalFormula, Fintype.card_fun, Fintype.card_perm, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, Nat.factorial_ne_zero]



end Problem
