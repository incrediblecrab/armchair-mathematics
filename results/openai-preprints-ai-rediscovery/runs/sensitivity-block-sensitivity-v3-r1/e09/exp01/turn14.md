```lean
namespace SingleMovingAddress

variable {I K : Type} [Fintype I]

theorem cube_induction (x : I → Bool) (P : (I → Bool) → Prop)
    (base : P x) (step : ∀ w j, P w → P (flip w {j})) : ∀ w, P w := by
  classical
  have all_flips (B : Finset I) : P (flip x B) := by
    induction B using Finset.induction_on with
    | empty =>
      have e : flip x (∅ : Finset I) = x := by
        funext k
        simp [flip]
      rw [e]
      exact base
    | @insert j B hj ih =>
      have add : flip (flip x B) {j} = flip x (insert j B) := by
        funext k
        by_cases e : k = j
        · subst k; simp [flip, hj]
        · simp [flip, e]
      rw [← add]
      exact step _ j ih
  intro w
  let B := Finset.univ.filter fun i => x i ≠ w i
  have e : flip x B = w := by
    funext i
    cases hx : x i <;> cases hw : w i <;> simp [B, flip, hx, hw]
  exact e ▸ all_flips B

private theorem twice (w : I → Bool) (i : I) : flip (flip w {i}) {i} = w := by
  classical
  funext k
  by_cases e : k = i <;> simp [flip, e]

private theorem commute (w : I → Bool) (i j : I) :
    flip (flip w {i}) {j} = flip (flip w {j}) {i} := by
  classical
  funext k
  by_cases a : k ∈ ({i} : Finset I) <;> by_cases b : k ∈ ({j} : Finset I) <;>
    simp only [flip, a, b, if_true, if_false]

theorem factor_address (addr : (I → Bool) → K)
    (budget : ∀ z, (Finset.univ.filter fun j => addr (flip z {j}) ≠ addr z).card ≤ 1) :
    (∃ a, ∀ w, addr w = a) ∨
      ∃ (i : I) (c : Bool → K), c false ≠ c true ∧ ∀ w, addr w = c (w i) := by
  classical
  have unique {w : I → Bool} {i j : I}
      (hi : addr (flip w {i}) ≠ addr w) (hj : addr (flip w {j}) ≠ addr w) : i = j :=
    Finset.card_le_one.mp (budget w) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
      j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  by_cases exists_edge : ∃ z i, addr (flip z {i}) ≠ addr z
  · obtain ⟨z, i, edge⟩ := exists_edge
    let c (b : Bool) : K := if b = z i then addr z else addr (flip z {i})
    have diff (b : Bool) : c (!b) ≠ c b := by
      cases hz : z i <;> cases b <;> simp [c, hz, edge, Ne.symm edge]
    have pair : ∀ w, addr w = c (w i) ∧ addr (flip w {i}) = c (!(w i)) := by
      refine cube_induction z (fun w => addr w = c (w i) ∧
        addr (flip w {i}) = c (!(w i))) ?_ ?_
      · cases hz : z i <;> simp [c, hz]
      · intro w j hw
        change addr w = c (w i) ∧ addr (flip w {i}) = c (!(w i)) at hw
        change addr (flip w {j}) = c ((flip w {j}) i) ∧
          addr (flip (flip w {j}) {i}) = c (!((flip w {j}) i))
        by_cases e : j = i
        · subst j
          have bit : (flip w {i}) i = !(w i) := by simp [flip]
          simpa only [bit, twice, Bool.not_not] using And.intro hw.2 hw.1
        · have cross : addr (flip w {i}) ≠ addr w := by
            rw [hw.2, hw.1]
            exact diff _
          have back : addr (flip (flip w {i}) {i}) ≠ addr (flip w {i}) := by
            rw [twice]
            exact Ne.symm cross
          have stay₀ : addr (flip w {j}) = addr w := by
            by_contra h
            exact e (unique h cross)
          have stay₁ : addr (flip (flip w {i}) {j}) = addr (flip w {i}) := by
            by_contra h
            exact e (unique h back)
          have bit : (flip w {j}) i = w i := by simp [flip, Ne.symm e]
          rw [commute w j i, stay₁, stay₀, bit]
          exact hw
    exact Or.inr ⟨i, c, diff true, fun w => (pair w).1⟩
  · let z : I → Bool := fun _ => false
    refine Or.inl ⟨addr z, cube_induction z (fun w => addr w = addr z) rfl ?_⟩
    intro w j hw
    have stay : addr (flip w {j}) = addr w := by
      by_contra h
      exact exists_edge ⟨w, j, h⟩
    exact stay.trans hw

end SingleMovingAddress
```
