```lean
namespace FixedBoundaryRepair

attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V]

def reach (r : V → V → Prop) (i j : V) : Prop :=
  r i j ∨ ∃ k, r i k ∧ r k j

def cover (r : V → V → Prop) (O : V → Prop) (j : V) : Prop :=
  O j ∨ ∃ k, O k ∧ r k j

noncomputable def mass (z : V → ℚ) (p : V → Prop) : ℚ :=
  ∑ j, if p j then z j else 0

noncomputable def row (r : V → V → Prop) (z : V → ℚ) (i : V) : ℚ :=
  ∑ j, (signedNeighbor r i j : ℚ) * z j

def adj (r : V → V → Prop) (J O : V → Prop) : Option V → Option V → Prop
  | none, none => False
  | none, some j => O j
  | some i, none => J i
  | some i, some j => r i j

def weights (z : V → ℚ) (t : ℚ) : Option V → ℚ
  | none => t
  | some j => z j

theorem oriented {r : V → V → Prop} (hr : IsOriented r) {J O : V → Prop}
    (disj : ∀ i, J i → ¬ O i) : IsOriented (adj r J O) := by
  constructor
  · intro a
    cases a with
    | none => exact id
    | some i => exact hr.loopless i
  · intro a b
    cases a <;> cases b <;> simp only [adj] <;> first
      | exact fun h => (h.elim)
      | exact fun h k => disj _ k h
      | exact disj _
      | exact fun h => hr.asymmetric h
      | trivial

private theorem row_mass {r : V → V → Prop} (hr : IsOriented r)
    (z : V → ℚ) (i : V) :
    row r z i = 2 * mass z (r i) - mass z (reach r i) := by
  unfold row mass
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : r i j
  · simp [signedNeighbor, firstNeighbors, secondNeighbors, reach, e] <;> ring
  · by_cases p : ∃ k, r i k ∧ r k j
    · have hne : j ≠ i := by
        rintro rfl
        obtain ⟨k, a, b⟩ := p
        exact hr.asymmetric a b
      simp [signedNeighbor, firstNeighbors, secondNeighbors, reach, e, p, hne]
    · simp [signedNeighbor, firstNeighbors, secondNeighbors, reach, e, p]

private theorem reach_ss (r : V → V → Prop) (J O : V → Prop) (i j : V) :
    reach (adj r J O) (some i) (some j) ↔ reach r i j ∨ J i ∧ O j := by
  unfold reach
  constructor
  · rintro (e | ⟨_ | k, a, b⟩)
    · exact Or.inl (Or.inl e)
    · exact Or.inr ⟨a,b⟩
    · exact Or.inl (Or.inr ⟨k,a,b⟩)
  · rintro ((e | ⟨k,a,b⟩) | ⟨a,b⟩)
    · exact Or.inl e
    · exact Or.inr ⟨some k,a,b⟩
    · exact Or.inr ⟨none,a,b⟩

private theorem reach_sn (r : V → V → Prop) (J O : V → Prop) (i : V) :
    reach (adj r J O) (some i) none ↔ J i ∨ ∃ k, r i k ∧ J k := by
  constructor
  · rintro (e | ⟨_ | k,a,b⟩)
    · exact Or.inl e
    · exact False.elim b
    · exact Or.inr ⟨k,a,b⟩
  · rintro (e | ⟨k,a,b⟩)
    · exact Or.inl e
    · exact Or.inr ⟨some k,a,b⟩

private theorem reach_ns (r : V → V → Prop) (J O : V → Prop) (j : V) :
    reach (adj r J O) none (some j) ↔ cover r O j := by
  constructor
  · rintro (e | ⟨_ | k,a,b⟩)
    · exact Or.inl e
    · exact False.elim a
    · exact Or.inr ⟨k,a,b⟩
  · rintro (e | ⟨k,a,b⟩)
    · exact Or.inl e
    · exact Or.inr ⟨some k,a,b⟩

private theorem split_mass (z : V → ℚ) (t : ℚ) (p : Option V → Prop) :
    mass (weights z t) p = (if p none then t else 0) + mass z (fun j => p (some j)) := by
  unfold mass
  rw [Fintype.sum_option]
  rfl

theorem strict_repair {r : V → V → Prop} (hr : IsOriented r)
    (J O : V → Prop) (z : V → ℚ) (t : ℚ)
    (disj : ∀ i, J i → ¬ O i)
    (profit : mass z (cover r O) < 2 * mass z O)
    (seed : ∀ i, ¬ J i → 0 < row r z i)
    (closed : ∀ i k, ¬ J i → r i k → J k → t < row r z i)
    (budget : ∀ i, J i → mass z (fun j => O j ∧ ¬ reach r i j) < row r z i + t) :
    ∀ a, 0 < row (adj r J O) (weights z t) a := by
  have ho := oriented hr disj
  intro a
  rw [row_mass ho, split_mass, split_mass]
  cases a with
  | none =>
    have hn : ¬ reach (adj r J O) none none := by
      rintro (e | ⟨k,a,b⟩)
      · exact e
      · exact ho.asymmetric a b
    simpa only [hn, adj, if_false, zero_add, reach_ns] using
      (show 0 < 2 * mass z O - mass z (cover r O) from sub_pos.mpr profit)
      |> fun h => by simpa only [hn, adj, if_false, zero_add, reach_ns] using h
  | some i =>
    simp only [adj, reach_sn, reach_ss]
    by_cases hi : J i
    · have he : mass z (fun j => reach r i j ∨ O j) =
          mass z (reach r i) + mass z (fun j => O j ∧ ¬ reach r i j) := by
        unfold mass
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : reach r i j <;> simp [h]
      have hb := budget i hi
      rw [row_mass hr] at hb
      simp only [hi, true_or, true_and, if_true, he]
      linarith
    · have hs := seed i hi
      rw [row_mass hr] at hs
      simp only [hi, false_or, false_and, or_false, if_false, zero_add]
      by_cases hp : ∃ k, r i k ∧ J k
      · obtain ⟨k,hk,hj⟩ := hp
        have hc := closed i k hi hk hj
        rw [row_mass hr] at hc
        rw [if_pos ⟨k,hk,hj⟩]
        linarith
      · simpa [hp] using hs

end FixedBoundaryRepair
```
