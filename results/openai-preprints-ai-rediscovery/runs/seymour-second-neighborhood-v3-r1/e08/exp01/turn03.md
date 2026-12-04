```lean
namespace BatchInsertion

open _root_.Problem.Problem (signedNeighbor)
open _root_.Problem.Problem.InsertionRefit (reached)

variable {I V : Type}
attribute [local instance] Classical.propDecidable

def added (u v : I ↪ V) (H : Finset I) (a b : V) : Prop :=
  ∃ i, i ∈ H ∧ a = u i ∧ b = v i

def paid (u v : I ↪ V) (s : Equiv.Perm I) (H : Finset I) (a b : V) : Prop :=
  ∃ i, (i ∈ H ∨ s i ∈ H) ∧ a = u i ∧ b = v (s i)

def augmented (r : V → V → Prop) (u v : I ↪ V) (H : Finset I)
    (a b : V) : Prop := r a b ∨ added u v H a b

variable {r : V → V → Prop} (u v : I ↪ V) (s : Equiv.Perm I) (H : Finset I)

theorem oriented (hr : IsOriented r) (disj : ∀ i j, u i ≠ v j)
    (revMissing : ∀ i, ¬ r (v i) (u i)) :
    IsOriented (augmented r u v H) := by
  constructor
  · intro a ha
    rcases ha with h | ⟨i, _, he, hf⟩
    · exact hr.loopless a h
    · exact disj i i (he.symm.trans hf)
  · intro a b hab hba
    rcases hab with h | ⟨i, _, rfl, rfl⟩
    · rcases hba with k | ⟨j, _, rfl, rfl⟩
      · exact hr.asymmetric h k
      · exact revMissing j h
    · rcases hba with k | ⟨j, _, he, _⟩
      · exact revMissing i k
      · exact disj j i he.symm

variable
    (hK : ∀ i b, (r (v i) b ∧ ¬ reached r (u i) b) ↔ b = v (s i))
    (hL : ∀ i a, (r a (u i) ∧ ¬ reached r a (v i)) ↔ a = u (s.symm i))

include hK hL in
theorem reached_batch (disj : ∀ i j, u i ≠ v j) (a b : V) :
    reached (augmented r u v H) a b ↔
      reached r a b ∨ added u v H a b ∨ paid u v s H a b := by
  constructor
  · rintro ((h | h) | ⟨t, hat, htb⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · by_cases old : reached r a b
      · exact Or.inl old
      · rcases hat with ha | ⟨i, hi, ha, ht⟩
        · rcases htb with hb | ⟨j, hj, ht, hb⟩
          · exact (old (Or.inr ⟨t, ha, hb⟩)).elim
          · subst t
            subst b
            exact Or.inr (Or.inr ⟨s.symm j, Or.inr (by simpa using hj),
              (hL j a).mp ⟨ha, old⟩, by simp⟩)
        · subst a
          subst t
          rcases htb with hb | ⟨j, _, he, _⟩
          · exact Or.inr (Or.inr ⟨i, Or.inl hi, rfl, (hK i b).mp ⟨hb, old⟩⟩)
          · exact (disj j i he.symm).elim
  · rintro ((h | ⟨t, ha, hb⟩) | h | ⟨i, hi, rfl, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨t, Or.inl ha, Or.inl hb⟩
    · exact Or.inl (Or.inr h)
    · rcases hi with hi | hi
      · exact Or.inr ⟨v i, Or.inr ⟨i, hi, rfl, rfl⟩,
          Or.inl (((hK i _).mpr rfl).1)⟩
      · exact Or.inr ⟨u (s i), Or.inl (((hL (s i) (u i)).mpr (by simp)).1),
          Or.inr ⟨s i, hi, rfl, rfl⟩⟩

private theorem sign_formula [Fintype V] {R : V → V → Prop}
    (hr : IsOriented R) (a b : V) :
    signedNeighbor R a b = 2 * (if R a b then (1 : ℤ) else 0) -
      (if reached R a b then 1 else 0) := by
  by_cases ha : R a b
  · simp [signedNeighbor, firstNeighbors, secondNeighbors, reached, ha]
  · by_cases hp : ∃ t, R a t ∧ R t b
    · have hn : b ≠ a := by
        rintro rfl
        obtain ⟨t, hat, hta⟩ := hp
        exact hr.asymmetric hat hta
      simp [signedNeighbor, firstNeighbors, secondNeighbors, reached, ha, hp, hn]
    · simp [signedNeighbor, firstNeighbors, secondNeighbors, reached, ha, hp]

include hK hL in
theorem coeff_batch [Fintype V] (hr : IsOriented r)
    (disj : ∀ i j, u i ≠ v j)
    (missing : ∀ i, ¬ r (u i) (v i)) (revMissing : ∀ i, ¬ r (v i) (u i))
    (a b : V) :
    signedNeighbor (augmented r u v H) a b = signedNeighbor r a b +
      (if added u v H a b then (if reached r a b then (2 : ℤ) else 1) else 0) -
      (if paid u v s H a b then 1 else 0) := by
  have ho := oriented u v H hr disj revMissing
  simp only [sign_formula ho, sign_formula hr, reached_batch u v s H hK hL disj]
  by_cases ha : added u v H a b
  · have hn : ¬ r a b := by
      obtain ⟨i, _, rfl, rfl⟩ := ha
      exact missing i
    have np : ¬ paid u v s H a b := by
      obtain ⟨i, _, rfl, rfl⟩ := ha
      rintro ⟨j, _, ej, fj⟩
      have ij := u.injective ej
      subst j
      exact hr.loopless (v i) (((hK i (v i)).mpr fj).1)
    by_cases old : reached r a b <;> simp [augmented, ha, hn, np, old] <;> ring
  · by_cases hp : paid u v s H a b
    · have no : ¬ reached r a b := by
        obtain ⟨i, _, rfl, rfl⟩ := hp
        exact ((hK i _).mpr rfl).2
      have hn : ¬ r a b := fun h => no (Or.inl h)
      simp [augmented, ha, hp, no, hn]
    · simp [augmented, ha, hp]

end BatchInsertion
```
