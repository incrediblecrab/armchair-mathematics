```lean
namespace MarkedPivot

variable {I : Type} [Fintype I]

def crossing (g : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => g (flip x {i}) ≠ g x

def exits (g h : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => g (flip x {i}) = h (flip x {i})

private theorem colors (a b c d : Bool) (mark : a ≠ b) :
    ((c ≠ a ∨ d ≠ b) ↔ (c = d ∨ (c ≠ a ∧ d ≠ b))) ∧
    ¬ (c = d ∧ c ≠ a ∧ d ≠ b) ∧
    (c ≠ d → ¬ (c ≠ a ∧ d ≠ b) → c = a ∧ d = b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

-- At a marked pivot edge, every direction exiting the derivative support
-- uses one crossing across the two layers. A direction staying in the
-- support either uses two crossings or preserves both endpoint colors.
theorem crossing_account (g h : (I → Bool) → Bool) (x : I → Bool)
    (mark : g x ≠ h x) :
    (exits g h x).card + 2 * (crossing g x ∩ crossing h x).card =
      sensitivityAt g x + sensitivityAt h x := by
  classical
  have partition : crossing g x ∪ crossing h x =
      exits g h x ∪ (crossing g x ∩ crossing h x) := by
    ext i
    simp only [crossing, exits, Finset.mem_union, Finset.mem_inter,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact (colors _ _ _ _ mark).1
  have sep : Disjoint (exits g h x) (crossing g x ∩ crossing h x) := by
    apply Finset.disjoint_left.mpr
    intro i he hb
    simp only [exits, crossing, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and] at he hb
    exact (colors _ _ _ _ mark).2.1 ⟨he, hb⟩
  have total := Finset.card_union_add_card_inter (crossing g x) (crossing h x)
  rw [partition, Finset.card_union_of_disjoint sep] at total
  change _ = (crossing g x).card + (crossing h x).card
  omega

theorem frozen_if_one_spare (g h : (I → Bool) → Bool) (x : I → Bool)
    (mark : g x ≠ h x)
    (budget : sensitivityAt g x + sensitivityAt h x ≤ (exits g h x).card + 1)
    (i : I) (stays : g (flip x {i}) ≠ h (flip x {i})) :
    g (flip x {i}) = g x ∧ h (flip x {i}) = h x := by
  classical
  apply (colors _ _ _ _ mark).2.2 stays
  intro both
  have mem : i ∈ crossing g x ∩ crossing h x := by
    simpa only [crossing, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and] using both
  have pos := Finset.card_pos.mpr ⟨i, mem⟩
  have account := crossing_account g h x mark
  omega

end MarkedPivot
```
