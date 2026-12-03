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
  have hle : (d + 1) * q ≤ T.card := by
    rw [hT]
    omega
  have hsum : (∑ t : Fin (d + 1), (T.filter (fun j => f j = t)).card) = T.card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  by_contra! hsmall
  apply (Nat.not_lt_of_ge hle)
  calc
    T.card = ∑ t : Fin (d + 1), (T.filter (fun j => f j = t)).card := hsum.symm
    _ < ∑ _t : Fin (d + 1), q :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => hsmall t)
    _ = (d + 1) * q := by simp

theorem answer_P_of_blueprint
    (canonical_exists_unique : ∀ (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V], ∃! μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),
        IsCanonicalMap a b V μ)
    (row_powers_span : ∀ (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V],
      Submodule.span ℂ (Set.range (fun y : Fin a → V =>
        symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => y i)))) = ⊤)
    (bounded_core_span : ∀ (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V],
      2 ≤ a → ∀ y : Fin a → V, ∃ L : Fin (a * (a - 1) + 1) → V,
        symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => y i)) ∈
          Submodule.span ℂ {z : SymPow a (SymPow b V) |
            ∃ (w : Fin a → Fin b → V) (S : Finset (Fin b)),
              z = symMonomial a (SymPow b V) (fun i => symMonomial b V (w i)) ∧
              S.card ≤ (a - 1)^2 ∧
              ∀ j : Fin b, j ∉ S →
                ∃ t : Fin (a * (a - 1) + 1), ∀ i : Fin a, w i j = L t})
    (shared_columns_mem_range : ∀ (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]
      [FiniteDimensional ℂ V], 2 ≤ a →
      ∀ μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V), IsCanonicalMap a b V μ →
      ∀ (w : Fin a → Fin b → V) (S C : Finset (Fin b)) (x : V), Disjoint S C →
        (∀ j : Fin b, j ∉ S → ∀ i i' : Fin a, w i j = w i' j) →
        (∀ j ∈ C, ∀ i : Fin a, w i j = x) → (a - 1) * S.card ≤ C.card →
        symMonomial a (SymPow b V) (fun i => symMonomial b V (w i)) ∈ LinearMap.range μ) :
    P.{u} := by
  classical
  refine ⟨5, ?_⟩
  intro V _ _ _ a b ha hb
  obtain ⟨μ, hμ, hUnique⟩ := canonical_exists_unique a b V
  refine ⟨μ, hμ, ?_, hUnique⟩
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← row_powers_span a b V]
  apply Submodule.span_le.mpr
  rintro _ ⟨y, rfl⟩
  obtain ⟨L, hL⟩ := bounded_core_span a b V ha y
  refine (Submodule.span_le.mpr ?_) hL
  rintro _ ⟨w, S, rfl, hS, hPalette⟩
  let f : Fin b → Fin (a * (a - 1) + 1) := fun j =>
    if hj : j ∉ S then Classical.choose (hPalette j hj) else 0
  have hf (j : Fin b) (hj : j ∉ S) (i : Fin a) : w i j = L (f j) := by
    simpa only [f, dif_pos hj] using Classical.choose_spec (hPalette j hj) i
  have hbudget : S.card + (a * (a - 1) + 1) * ((a - 1) * (a - 1)^2) ≤ b :=
    (Nat.add_le_add_right hS _).trans ((assembly_budget a ha).trans (by omega))
  obtain ⟨t, ht⟩ := assembly_fiber S f hbudget
  refine shared_columns_mem_range a b V ha μ hμ w S
    ((Finset.univ \ S).filter (fun j => f j = t)) (L t) ?_ ?_ ?_
    ((Nat.mul_le_mul_left _ hS).trans ht)
  · apply Finset.disjoint_left.mpr
    intro j hj hC
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hC).1).2 hj
  · intro j hj i i'
    exact (hf j hj i).trans (hf j hj i').symm
  · intro j hj i
    obtain ⟨hj₀, hjt⟩ := Finset.mem_filter.mp hj
    simpa only [hjt] using hf j (Finset.mem_sdiff.mp hj₀).2 i



end Problem
