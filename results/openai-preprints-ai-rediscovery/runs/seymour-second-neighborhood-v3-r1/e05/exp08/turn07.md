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
      = load E u b := by
    unfold load
    apply Finset.sum_congr rfl
    intro a _
    by_cases hab : E a b <;> simp [source_entry, hab]
  have h₂ (b : B) : (∑ a, u a * (signedNeighbor (R E) (.inl a) (.inr (.inr b)) : ℚ))
      = -load E u b := by
    unfold load
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hab : E a b <;> simp [source_entry, hab]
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
  have e00 : splitInc 0 0 := Or.inl rfl
  have e11 : splitInc 1 1 := Or.inl rfl
  have e02 : splitInc 0 2 := Or.inr rfl
  have e12 : splitInc 1 2 := Or.inr rfl
  have e01 : ¬ splitInc 0 1 := by unfold splitInc; decide
  have e10 : ¬ splitInc 1 0 := by unfold splitInc; decide
  simp [load, Fin.sum_univ_two, e00, e11, e02, e12, e01, e10] at h₀ h₁ h₂
  linarith

theorem triangle_columns {A B : Type} [Fintype A] [Fintype B] (E : A → B → Prop)
    {a : A} {b : B} (hab : E a b) (t : W A B) :
    signedNeighbor (R E) (.inl a) t +
      signedNeighbor (R E) (.inr (.inl b)) t +
      signedNeighbor (R E) (.inr (.inr b)) t ≤ 0 := by
  classical
  rcases t with x | (x | x)
  · norm_num [signedNeighbor, firstNeighbors, secondNeighbors, R, Sum.exists]
  · by_cases hax : E a x
    · have hex : ∃ k, E k x := ⟨a, hax⟩
      norm_num [signedNeighbor, firstNeighbors, secondNeighbors, R, Sum.exists, hax, hex]
    · by_cases hex : ∃ k, E k x <;>
        norm_num [signedNeighbor, firstNeighbors, secondNeighbors, R, Sum.exists, hax, hex]
  · by_cases hbx : b = x
    · subst x
      norm_num [signedNeighbor, firstNeighbors, secondNeighbors, R, Sum.exists, hab]
    · by_cases hax : E a x <;>
        norm_num [signedNeighbor, firstNeighbors, secondNeighbors, R, Sum.exists,
          hbx, Ne.symm hbx, hax]

theorem missing_bound_sharp :
    let H : Finset (Fin 4) := {1, 2}
    let S (a b : Fin 4) := (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)
    (H.filter (fun c => ¬ S 0 c)).card + (H.filter (fun c => ¬ S c 3)).card = H.card ∧
      ¬ ∃ c ∈ H, S 0 c ∧ S c 3 := by
  decide

end MatchedInterface
```
