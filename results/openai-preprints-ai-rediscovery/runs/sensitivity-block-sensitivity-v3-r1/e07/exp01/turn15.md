```lean
namespace FixedSlice

noncomputable def D {I : Type} (f : (I → Bool) → Bool) (i : I)
    (x : I → Bool) : Bool := decide (f (flip x {i}) ≠ f x)

def Degree {I : Type} : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ i, Degree d (D f i)

noncomputable def fourth {I : Type} (f : (I → Bool) → Bool) (a b c d : I) :=
  D (D (D (D f a) b) c) d

private theorem comm {I : Type} (f : (I → Bool) → Bool) (i j : I) :
    D (D f i) j = D (D f j) i := by
  have swap (x : I → Bool) (A B : Finset I) :
      flip (flip x A) B = flip (flip x B) A := by
    funext k
    by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [flip, ha, hb]
  have four (a b c d : Bool) :
      decide (decide (a ≠ b) ≠ decide (c ≠ d)) =
        decide (decide (a ≠ c) ≠ decide (b ≠ d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  funext x
  unfold D
  rw [swap x {j} {i}]
  exact four _ _ _ _

private theorem twice {I : Type} (f : (I → Bool) → Bool) (i : I) :
    D (D f i) i = fun _ => false := by
  funext x
  have back : flip (flip x {i}) {i} = x := by
    funext k
    by_cases hk : k = i <;> simp [flip, hk]
  cases hx : f x <;> cases hy : f (flip x {i}) <;> simp [D, back, hx, hy]

private theorem zero_D {I : Type} (i : I) : D (fun _ => false) i = fun _ => false := by
  funext u
  simp [D]

theorem distinct_four {I : Type} (f : (I → Bool) → Bool)
    (a b c d : I) (x : I → Bool) (hx : fourth f a b c d x = true) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  unfold fourth at hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; subst b; rw [twice, zero_D, zero_D] at hx; contradiction
  · intro h; subst c; rw [comm f a b, twice, zero_D] at hx; contradiction
  · intro h; subst d; rw [comm f a b, comm (D f b) a c, twice] at hx; contradiction
  · intro h; subst c; rw [twice, zero_D] at hx; contradiction
  · intro h; subst d; rw [comm (D f a) b c, twice] at hx; contradiction
  · intro h; subst d; rw [twice] at hx; contradiction

private theorem constant_of_stationary {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (stay : ∀ i x, f (flip x {i}) = f x) : Degree 0 f := by
  classical
  intro x y
  have move (S : Finset I) : f (flip x S) = f x := by
    induction S using Finset.induction_on with
    | empty =>
      have e : flip x ∅ = x := by funext k; simp [flip]
      rw [e]
    | @insert i T hi ih =>
      have e : flip x (insert i T) = flip (flip x T) {i} := by
        funext k
        by_cases hk : k = i
        · subst k; simp [flip, hi]
        · simp [flip, hk]
      rw [e, stay, ih]
  let S := Finset.univ.filter fun k => y k ≠ x k
  have e : flip x S = y := by
    funext k
    cases hx : x k <;> cases hy : y k <;> simp [flip, S, hx, hy]
  exact (e ▸ move S).symm

theorem cubic_iff {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    Degree 3 f ↔ ∀ a b c d x, fourth f a b c d x = false := by
  constructor
  · intro hd a b c d x
    have h := hd a b c (flip x {d}) x
    change decide (D (D (D f a) b) c (flip x {d}) ≠ D (D (D f a) b) c x) = false
    simp [h]
  · intro all a b c
    apply constant_of_stationary
    intro d x
    have h := all a b c d x
    change decide (D (D (D f a) b) c (flip x {d}) ≠ D (D (D f a) b) c x) = false at h
    simpa using h

noncomputable def pin {I : Type} (x : I → Bool) (E : Finset I) (u : I → Bool) :
    I → Bool := fun i => if i ∈ E then x i else u i

noncomputable def freeze {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (E : Finset I) := fun u => f (pin x E u)

theorem D_freeze {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (E : Finset I) (i : I) :
    D (freeze f x E) i = if i ∈ E then fun _ => false else freeze (D f i) x E := by
  classical
  funext u
  by_cases hi : i ∈ E
  · have eq : pin x E (flip u {i}) = pin x E u := by
      funext k
      by_cases hk : k = i
      · subst k; simp [pin, hi]
      · simp [pin, flip, hk]
    simp [D, freeze, hi, eq]
  · have eq : pin x E (flip u {i}) = flip (pin x E u) {i} := by
      funext k
      by_cases hk : k = i
      · subst k; simp [pin, flip, hi]
      · simp [pin, flip, hk]
    simp [D, freeze, hi, eq]

theorem fourth_freeze {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (E : Finset I) (a b c d : I) :
    fourth (freeze f x E) a b c d =
      if a ∉ E ∧ b ∉ E ∧ c ∉ E ∧ d ∉ E then freeze (fourth f a b c d) x E
      else fun _ => false := by
  classical
  by_cases ha : a ∈ E <;> by_cases hb : b ∈ E <;>
    by_cases hc : c ∈ E <;> by_cases hd : d ∈ E <;>
    simp [fourth, D_freeze, ha, hb, hc, hd, zero_D]

theorem cubic_on_slice {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (deg : Degree 4 f) (E : Finset I)
    (noQuartet : ∀ a b c d : I, a ∉ E → b ∉ E → c ∉ E → d ∉ E →
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) →
      ¬ (∀ u, fourth f a b c d u = true)) (x : I → Bool) :
    Degree 3 (freeze f x E) := by
  classical
  apply (cubic_iff _).mpr
  intro a b c d u
  rw [fourth_freeze]
  split_ifs with h
  · rcases h with ⟨ha,hb,hc,hd⟩
    change fourth f a b c d (pin x E u) = false
    cases hit : fourth f a b c d (pin x E u) with
    | false => rfl
    | true =>
      exact False.elim (noQuartet a b c d ha hb hc hd (distinct_four f _ _ _ _ _ hit)
        (fun v => (deg a b c d v (pin x E u)).trans hit))
  · rfl

theorem freeze_sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (E : Finset I) : sensitivity (freeze f x E) ≤ sensitivity f := by
  classical
  apply Finset.sup_le
  intro y _
  calc
    sensitivityAt (freeze f x E) y ≤ sensitivityAt f (pin x E y) := by
      apply Finset.card_le_card
      intro i hi
      have h : D (freeze f x E) i y = true := decide_eq_true (Finset.mem_filter.mp hi).2
      rw [D_freeze] at h
      by_cases he : i ∈ E
      · simp [he] at h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [he, freeze, D] using h⟩
    _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

theorem controls {I : Type} [DecidableEq I] (f : (I → Bool) → Bool)
    (x : I → Bool) (E A : Finset I)
    (agree : ∀ u v, (∀ i ∈ A, u i = v i) → freeze f x E u = freeze f x E v) :
    ∀ B : Finset I, Disjoint B E → f (flip x B) = f (flip x (B ∩ A)) := by
  intro B dis
  have unpin (T : Finset I) (sub : T ⊆ B) : pin x E (flip x T) = flip x T := by
    funext k
    by_cases hk : k ∈ E
    · have hT : k ∉ T := fun ht => Finset.disjoint_left.mp dis (sub ht) hk
      simp [pin, flip, hk, hT]
    · simp [pin, hk]
  have h := agree (flip x B) (flip x (B ∩ A)) (by
    intro i hi
    simp [flip, hi])
  simpa only [freeze, unpin B Finset.Subset.rfl, unpin _ Finset.inter_subset_left] using h

end FixedSlice
```
