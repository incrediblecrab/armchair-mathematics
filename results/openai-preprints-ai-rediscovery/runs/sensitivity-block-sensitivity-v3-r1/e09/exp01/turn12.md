```lean
namespace MarkedPivot

variable {I : Type} [Fintype I]

noncomputable def crossing (g : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => g (flip x {i}) ≠ g x

noncomputable def exits (g h : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => g (flip x {i}) = h (flip x {i})

private theorem colors (a b c d : Bool) (mark : a ≠ b) :
    ((c ≠ a ∨ d ≠ b) ↔ (c = d ∨ (c ≠ a ∧ d ≠ b))) ∧
    ¬ (c = d ∧ c ≠ a ∧ d ≠ b) ∧
    (c ≠ d → ¬ (c ≠ a ∧ d ≠ b) → c = a ∧ d = b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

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

variable {A J : Type} [Fintype A] [Fintype J]

private theorem left_flip (a : A → Bool) (z : J → Bool) (i : A) :
    flip (Sum.elim a z) {Sum.inl i} = Sum.elim (flip a {i}) z := by
  classical
  funext k
  cases k <;> simp [flip]

private theorem right_flip (a : A → Bool) (z : J → Bool) (j : J) :
    flip (Sum.elim a z) {Sum.inr j} = Sum.elim a (flip z {j}) := by
  classical
  funext k
  cases k <;> simp [flip]

private theorem flip_ne (a : A → Bool) (i : A) : flip a {i} ≠ a := by
  intro eq
  have e := congrFun eq i
  cases h : a i <;> simp [flip, h] at e

-- When a minimum-density derivative has one mark per address fiber,
-- every address bit exits there. The remaining exits count *exactly*
-- the exterior directions that move the mark; no affinity is assumed.
theorem graph_exits (g h : (A ⊕ J → Bool) → Bool)
    (addr : (J → Bool) → (A → Bool))
    (graph : ∀ a z, g (Sum.elim a z) ≠ h (Sum.elim a z) ↔ a = addr z)
    (z : J → Bool) :
    (exits g h (Sum.elim (addr z) z)).card = Fintype.card A +
      (Finset.univ.filter fun j => addr z ≠ addr (flip z {j})).card := by
  classical
  have off (a : A → Bool) (w : J → Bool) :
      g (Sum.elim a w) = h (Sum.elim a w) ↔ a ≠ addr w := by
    simpa only [not_not] using not_congr (graph a w)
  let moving := Finset.univ.filter fun j => addr z ≠ addr (flip z {j})
  have partition : exits g h (Sum.elim (addr z) z) =
      (Finset.univ : Finset A).disjSum moving := by
    ext k
    cases k with
    | inl i => simp [exits, left_flip, off, flip_ne]
    | inr j => simp [exits, right_flip, off, moving]
  rw [partition, Finset.card_disjSum, Finset.card_univ]

end MarkedPivot
```
