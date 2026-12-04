```lean
namespace PairRepairMerge

open _root_.Problem.Problem
open _root_.Problem.Problem.InsertionRefit
attribute [local instance] Classical.propDecidable

variable {V : Type}

/-- Delete `none` and redirect its incoming arcs to `s`, retaining the
outgoing arcs of `s`. The weight of `s` will be chosen independently. -/
def merge (r : Option V → Option V → Prop) (s i j : V) : Prop :=
  r (some i) (some j) ∨ r (some i) none ∧ j = s

def hits (r : Option V → Option V → Prop) (s i : V) : Prop :=
  r (some i) none ∨ r (some i) (some s)

theorem oriented {r : Option V → Option V → Prop} (hr : IsOriented r) {s : V}
    (hs : ¬ r (some s) none)
    (hc : ¬ ∃ k, r (some s) (some k) ∧ r (some k) none) :
    IsOriented (merge r s) := by
  constructor
  · intro i
    rintro (h | ⟨h, rfl⟩)
    · exact hr.loopless _ h
    · exact hs h
  · intro i j
    rintro (h | ⟨h, rfl⟩) (k | ⟨k, rfl⟩)
    · exact hr.asymmetric h k
    · exact hc ⟨_, h, k⟩
    · exact hc ⟨_, k, h⟩
    · exact hs k

theorem reach_other {r : Option V → Option V → Prop} {s i j : V} (hj : j ≠ s)
    (h : reached (merge r s) i j) :
    reached r (some i) (some j) ∨ r (some i) none ∧ r (some s) (some j) := by
  rcases h with (h | ⟨_, he⟩) | ⟨k, hik, hkj⟩
  · exact Or.inl (Or.inl h)
  · exact (hj he).elim
  · rcases hkj with hkj | ⟨_, he⟩
    · rcases hik with hik | ⟨hid, rfl⟩
      · exact Or.inl (Or.inr ⟨some k, hik, hkj⟩)
      · exact Or.inr ⟨hid, hkj⟩
    · exact (hj he).elim

theorem reach_head {r : Option V → Option V → Prop} {s i : V}
    (hs : ¬ r (some s) none) (hr : IsOriented r)
    (h : reached (merge r s) i s) :
    reached r (some i) none ∨ reached r (some i) (some s) := by
  rcases h with (h | ⟨h, _⟩) | ⟨k, hik, hks⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inl h)
  · rcases hik with hik | ⟨_, rfl⟩
    · rcases hks with hks | ⟨hkd, _⟩
      · exact Or.inr (Or.inr ⟨some k, hik, hks⟩)
      · exact Or.inl (Or.inr ⟨some k, hik, hkd⟩)
    · rcases hks with hloop | ⟨hsd, _⟩
      · exact (hr.loopless _ hloop).elim
      · exact (hs hsd).elim

noncomputable def flag (p : Prop) : ℚ := if p then 1 else 0

noncomputable def score {X : Type} (r : X → X → Prop) (i j : X) : ℚ :=
  2 * flag (r i j) - flag (reached r i j)

theorem score_eq_signed {X : Type} [Fintype X] {r : X → X → Prop}
    (hr : IsOriented r) (i j : X) : score r i j = (signedNeighbor r i j : ℚ) := by
  by_cases h : r i j
  · simp [score, flag, reached, signedNeighbor, firstNeighbors, secondNeighbors, h]
  · by_cases hp : ∃ k, r i k ∧ r k j
    · have hne : j ≠ i := by
        rintro rfl
        obtain ⟨k, hik, hki⟩ := hp
        exact hr.asymmetric hik hki
      simp [score, flag, reached, signedNeighbor, firstNeighbors, secondNeighbors, h, hp, hne]
    · simp [score, flag, reached, signedNeighbor, firstNeighbors, secondNeighbors, h, hp]

def novel (r : Option V → Option V → Prop) (s i j : V) : Prop :=
  r (some i) none ∧ r (some s) (some j) ∧ ¬ reached r (some i) (some j)

theorem other_bound (r : Option V → Option V → Prop) (s i j : V) (hj : j ≠ s) :
    score r (some i) (some j) - flag (novel r s i j) ≤ score (merge r s) i j := by
  have hedge : merge r s i j ↔ r (some i) (some j) := by simp [merge, hj]
  have hreach := @reach_other V r s i j hj
  unfold score
  by_cases ho : reached r (some i) (some j) <;>
      by_cases hn : reached (merge r s) i j <;>
      by_cases he : r (some i) (some j)
  all_goals first
    | solve
      | simp [flag, novel, ho, hn, hedge, he]
      | have hp := (hreach hn).resolve_left ho
        simp [flag, novel, hp.1, hp.2, ho, hn, hedge, he]
      | by_cases hv : novel r s i j <;> simp [flag, hv, ho, hn, hedge, he]

theorem head_inside {r : Option V → Option V → Prop} {s i : V} (h : hits r s i) :
    score (merge r s) i s = 1 := by
  have ha : merge r s i s := h.elim (fun h => Or.inr ⟨h, rfl⟩) Or.inl
  have hh : reached (merge r s) i s := Or.inl ha
  norm_num [score, flag, ha, hh]

/-- Every exterior row not redirected can pay at least the lighter endpoint
weight whenever it acquires a negative coefficient in the merged column. -/
theorem head_outside {r : Option V → Option V → Prop} {s i : V}
    (hs : ¬ r (some s) none) (hr : IsOriented r) (hi : ¬ hits r s i)
    (a b t : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    score r (some i) none * a + score r (some i) (some s) * b -
        score (merge r s) i s * t ≤ max 0 (t - min a b) := by
  have hd : ¬ r (some i) none := fun h => hi (Or.inl h)
  have he : ¬ r (some i) (some s) := fun h => hi (Or.inr h)
  have hn : ¬ merge r s i s := by simp [merge, he, hd]
  have h0 := le_max_left (0 : ℚ) (t - min a b)
  have h1 := le_max_right (0 : ℚ) (t - min a b)
  have h2 := min_le_left a b
  have h3 := min_le_right a b
  by_cases hm : reached (merge r s) i s <;>
      by_cases hx : reached r (some i) none <;>
      by_cases hy : reached r (some i) (some s)
  all_goals first
    | exact ((reach_head hs hr hm).elim hx hy).elim
    | simp only [score, flag, hd, he, hn, hm, hx, hy, if_true, if_false,
        mul_zero, zero_sub, neg_one_mul, zero_mul] <;> linarith

end PairRepairMerge
```
