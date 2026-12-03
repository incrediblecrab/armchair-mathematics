```lean
namespace MatchedInterface

open _root_.Problem.Problem

abbrev W (A B : Type) := A ⊕ (B ⊕ B)

def R {A B : Type} (E : A → B → Prop) : W A B → W A B → Prop
  | .inl a, .inr (.inl b) => E a b
  | .inr (.inl b), .inr (.inr c) => b = c
  | .inr (.inr _), .inl _ => True
  | _, _ => False

def budget {A B : Type} : W A B → ℚ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => -1

open scoped Classical in
noncomputable def load {A B : Type} [Fintype A] (E : A → B → Prop)
    (u : A → ℚ) (b : B) : ℚ :=
  ∑ a, u a * ((if E a b then (1 : ℤ) else 0) : ℚ)

open scoped Classical in
theorem source_entry {A B : Type} [Fintype A] [Fintype B] (E : A → B → Prop)
    (a : A) (t : W A B) :
    signedNeighbor (R E) (.inl a) t =
      match t with
      | .inl _ => 0
      | .inr (.inl b) => if E a b then 1 else 0
      | .inr (.inr b) => -(if E a b then 1 else 0) := by
  classical
  rcases t with x | (b | b)
  · simp [signedNeighbor, firstNeighbors, secondNeighbors, R, Sum.exists]
  · simp [signedNeighbor, firstNeighbors, secondNeighbors, R, Sum.exists]
  · by_cases h : E a b <;>
      simp [signedNeighbor, firstNeighbors, secondNeighbors, R, Sum.exists, h]

theorem row_iff_exact_cover {A B : Type} [Fintype A] [Fintype B]
    (E : A → B → Prop) (u : A → ℚ) :
    (∀ t : W A B, (∑ a, u a * (signedNeighbor (R E) (.inl a) t : ℚ)) ≤ budget t) ↔
      ∀ b, load E u b = 1 := by
  classical
  have h₁ (b : B) : (∑ a, u a * (signedNeighbor (R E) (.inl a) (.inr (.inl b)) : ℚ))
      = load E u b := by simp only [source_entry, load]
  have h₂ (b : B) : (∑ a, u a * (signedNeighbor (R E) (.inl a) (.inr (.inr b)) : ℚ))
      = -load E u b := by simp only [source_entry, load, Int.cast_neg, mul_neg,
        Finset.sum_neg_distrib]
  constructor
  · intro h b
    have hupper := h (.inr (.inl b))
    have hlower := h (.inr (.inr b))
    rw [h₁] at hupper
    rw [h₂] at hlower
    change load E u b ≤ 1 at hupper
    change -load E u b ≤ -1 at hlower
    linarith
  · intro h t
    rcases t with a | (b | b)
    · simp [source_entry, budget]
    · rw [h₁, h]; exact le_rfl
    · rw [h₂, h]; exact le_rfl

def splitInc (a : Fin 2) (b : Fin 3) : Prop := a.val = b.val ∨ b = 2

theorem split_infeasible :
    ¬ ∃ u : Fin 2 → ℚ, ∀ t : W (Fin 2) (Fin 3),
      (∑ a, u a * (signedNeighbor (R splitInc) (.inl a) t : ℚ)) ≤ budget t := by
  rintro ⟨u, hu⟩
  have h := (row_iff_exact_cover splitInc u).mp hu
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  norm_num [load, Fin.sum_univ_two, splitInc] at h₀ h₁ h₂
  linarith

end MatchedInterface
```
