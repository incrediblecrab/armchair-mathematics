```lean
namespace TwoRowWall

/-- An accepting square missing its upper corner. The four tests imply that
the two added coordinates are distinct and neither belongs to `S`. -/
def UpperHole {I : Type} [DecidableEq I] (G : Finset I → Prop) (D : Finset I) : Prop :=
  ∃ (S : Finset I) (i j : I), S ⊆ D ∧ i ∈ D ∧ j ∈ D ∧
    G S ∧ G (insert i S) ∧ G (insert j S) ∧ ¬G (insert i (insert j S))

private theorem fill {I : Type} [DecidableEq I] (G : Finset I → Prop) (D : Finset I)
    (base : G ∅) (single : ∀ i ∈ D, G {i}) (noHole : ¬UpperHole G D) :
    ∀ S ⊆ D, G S := by
  classical
  have walk (S : Finset I) (sub : S ⊆ D) :
      G S ∧ ∀ i ∈ D, G (insert i S) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨base, fun i hi => by simpa using single i hi⟩
    | @insert j S hj ih =>
      have hS : S ⊆ D := (Finset.subset_insert j S).trans sub
      have hD : j ∈ D := sub (Finset.mem_insert_self j S)
      obtain ⟨atS, extS⟩ := ih hS
      refine ⟨extS j hD, ?_⟩
      intro i hi
      by_contra bad
      exact noHole ⟨S, i, j, hS, hi, hD, atS, extS i hi, extS j hD, bad⟩
  exact fun S hS => (walk S hS).1

private theorem first_rise {I : Type} [DecidableEq I] (G : Finset I → Prop)
    (D : Finset I) (bottom : ¬G ∅) (top : G D) :
    ∃ (S : Finset I) (i : I), S ⊆ D ∧ i ∈ D ∧ i ∉ S ∧ ¬G S ∧ G (insert i S) := by
  classical
  induction D using Finset.induction_on with
  | empty => exact (bottom top).elim
  | @insert j D hj ih =>
    by_cases h : G D
    · obtain ⟨S, i, sub, hi, fresh, lo, up⟩ := ih h
      exact ⟨S, i, sub.trans (Finset.subset_insert j D),
        Finset.mem_insert_of_mem hi, fresh, lo, up⟩
    · exact ⟨D, j, Finset.subset_insert j D, Finset.mem_insert_self j D, hj, h, top⟩

/-- A two-row search constraint. All additions from `C` at `B` are quiet;
in the reverse direction only `d` may fail. Either one of the two indicated
upper sheets already has a missing upper corner, or the entire `B` sheet
accepts and the adjacent `B.erase d` sheet has a missing *lower* corner.
No values outside the union of the two rows are used. -/
theorem quiet_pair_wall {I : Type} [DecidableEq I] (f : (I → Bool) → Bool)
    (x : I → Bool) (B C : Finset I) (d : I) (hd : d ∈ B) (sep : Disjoint B C)
    (hitB : f (flip x B) ≠ f x) (hitC : f (flip x C) ≠ f x)
    (deletion : f (flip x (B.erase d)) = f x)
    (quietB : ∀ i ∈ C, f (flip x (insert i B)) ≠ f x)
    (quietC : ∀ i ∈ B, i ≠ d → f (flip x (insert i C)) ≠ f x) :
    let G := fun A : Finset I => f (flip x A) ≠ f x
    UpperHole (fun S => G (B ∪ S)) C ∨
    UpperHole (fun S => G (C ∪ S)) (B.erase d) ∨
    ((∀ S ⊆ C, G (B ∪ S)) ∧ G (B.erase d ∪ C) ∧
      ∃ (S : Finset I) (i : I), S ⊆ C ∧ i ∈ C ∧ i ∉ S ∧ i ≠ d ∧
        ¬G (B.erase d ∪ S) ∧ G (B.erase d ∪ insert i S) ∧
        G (B ∪ S) ∧ G (B ∪ insert i S)) := by
  classical
  let G := fun A : Finset I => f (flip x A) ≠ f x
  change UpperHole (fun S => G (B ∪ S)) C ∨ _
  by_cases hb : UpperHole (fun S => G (B ∪ S)) C
  · exact Or.inl hb
  right
  by_cases hc : UpperHole (fun S => G (C ∪ S)) (B.erase d)
  · exact Or.inl hc
  right
  have joins (A : Finset I) (i : I) : A ∪ {i} = insert i A := by
    ext k
    simp [or_comm]
  have wall := fill (fun S => G (B ∪ S)) C
    (by simpa [G] using hitB)
    (fun i hi => by simpa only [joins, G] using quietB i hi) hb
  have reverseWall := fill (fun S => G (C ∪ S)) (B.erase d)
    (by simpa [G] using hitC)
    (fun i hi => by
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hi
      simpa only [joins, G] using quietC i mem ne) hc
  have top : G (B.erase d ∪ C) := by
    rw [Finset.union_comm]
    exact reverseWall _ Finset.Subset.rfl
  have bottom : ¬G (B.erase d ∪ ∅) := by simpa [G] using deletion
  obtain ⟨S, i, sub, hi, fresh, lo, up⟩ :=
    first_rise (fun S => G (B.erase d ∪ S)) C bottom top
  have ne : i ≠ d := fun e => Finset.disjoint_left.mp sep (e ▸ hd) hi
  exact ⟨wall, top, S, i, sub, hi, fresh, ne, lo, up, wall S sub,
    wall (insert i S) (Finset.insert_subset hi sub)⟩

end TwoRowWall
```
