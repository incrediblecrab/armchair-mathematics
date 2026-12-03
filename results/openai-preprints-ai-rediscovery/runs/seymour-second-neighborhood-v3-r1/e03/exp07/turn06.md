```lean
namespace PaleyCoreMasks

abbrev I := Fin 5

def label : I → HallPaley.X := ![1, 5, 6, 9, 7]

def pred (j : I) : Finset I := {j - 1, j - 2}

def closure (A : Finset I) : Finset I := A ∪ A.biUnion pred

theorem labels :
    Finset.univ.image label = Finset.univ \ HallPaley.H ∧
    ∀ i j : I, HallPaley.r (label i) (label j) ↔ i ∈ pred j := by
  decide

def Safe (y : I → ℤ) (A : Finset I) : Prop :=
  2 * A.sum y ≤ (closure A).sum y

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask_test :
    ∀ A : Finset I, 2 * A.card ≤ (closure A).card ↔ A.card ≤ 2 := by
  decide

theorem core_rigid (y : I → ℤ) (h : ∀ j, Safe y (pred j)) :
    ∀ i, y i = y 0 := by
  have pairBound (i a b c d : I) (hp : pred i = {a,b})
      (hc : closure (pred i) = {a,b,c,d})
      (hn : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
      y a + y b ≤ y c + y d := by
    obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := hn
    have hi := h i
    unfold Safe at hi
    rw [hc, hp] at hi
    simp [Finset.sum_insert, hab, hac, had, hbc, hbd, hcd] at hi
    omega
  have h0 := pairBound 0 4 3 1 2 (by decide) (by decide) (by decide)
  have h1 := pairBound 1 0 4 2 3 (by decide) (by decide) (by decide)
  have h2 := pairBound 2 1 0 3 4 (by decide) (by decide) (by decide)
  have h3 := pairBound 3 2 1 4 0 (by decide) (by decide) (by decide)
  have h4 := pairBound 4 3 2 0 1 (by decide) (by decide) (by decide)
  have cases5 : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  intro i
  rcases cases5 i with rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | linarith only [h0, h1, h2, h3, h4]

theorem const_safe (A : Finset I) {c : ℤ} (hc : 0 < c) :
    Safe (fun _ => c) A ↔ A.card ≤ 2 := by
  calc
    _ ↔ (2 * (A.card : ℤ)) * c ≤ ((closure A).card : ℤ) * c := by
      simp [Safe, Finset.sum_const, mul_assoc]
    _ ↔ 2 * (A.card : ℤ) ≤ ((closure A).card : ℤ) := mul_le_mul_iff_left₀ hc
    _ ↔ 2 * A.card ≤ (closure A).card := by omega
    _ ↔ _ := mask_test A

theorem masks_iff {U : Type} (A : U → Finset I) :
    (∃ y : I → ℤ, (∀ i, 0 ≤ y i) ∧ (∃ i, 0 < y i) ∧
      (∀ j, Safe y (pred j)) ∧ ∀ u, Safe y (A u)) ↔
    ∀ u, (A u).card ≤ 2 := by
  constructor
  · rintro ⟨y, _, hpos, hin, hout⟩
    have he := funext (core_rigid y hin)
    obtain ⟨i, hi⟩ := hpos
    have hc : 0 < y 0 := (core_rigid y hin i) ▸ hi
    intro u
    apply (const_safe (A u) hc).mp
    exact he ▸ hout u
  · intro h
    have hp : ∀ j : I, (pred j).card ≤ 2 := by decide
    refine ⟨fun _ => 1, fun _ => (by decide : (0 : ℤ) ≤ 1),
      ⟨0, (by decide : (0 : ℤ) < 1)⟩, ?_, ?_⟩
    · exact fun j => (const_safe (pred j) (c := 1) (by decide)).mpr (hp j)
    · exact fun u => (const_safe (A u) (c := 1) (by decide)).mpr (h u)

end PaleyCoreMasks
```
