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


private theorem assembly_budget (a : ℕ) (ha : 2 ≤ a) :
    (a - 1)^2 + (a * (a - 1) + 1) * ((a - 1) * (a - 1)^2) ≤ a^5 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = n + 2 := ⟨a - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega]
  ring_nf
  omega

private theorem assembly_fiber {b d q : ℕ} (S : Finset (Fin b))
    (f : Fin b → Fin (d + 1)) (h : S.card + (d + 1) * q ≤ b) :
    ∃ t : Fin (d + 1), q ≤ ((Finset.univ \ S).filter (fun j => f j = t)).card := by
  classical
  let T := Finset.univ \ S
  have hT : T.card = b - S.card := by
    dsimp [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have hsum : (∑ t : Fin (d + 1), (T.filter (fun j => f j = t)).card) = T.card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  by_contra! hsmall
  have hlt : (∑ t : Fin (d + 1), (T.filter (fun j => f j = t)).card) <
      ∑ _t : Fin (d + 1), q :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => hsmall t)
  rw [hsum] at hlt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  omega



end Problem
