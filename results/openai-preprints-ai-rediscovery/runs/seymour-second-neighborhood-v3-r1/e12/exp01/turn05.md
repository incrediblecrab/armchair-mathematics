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
  ∑ j, (Problem.signedNeighbor r i j : ℚ) * z j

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
      | exact fun h => h.elim
      | exact fun h k => disj _ k h
      | exact disj _
      | exact fun h => hr.asymmetric h

theorem row_mass {r : V → V → Prop} (hr : IsOriented r) (z : V → ℚ) (i : V) :
    row r z i = 2 * mass z (r i) - mass z (reach r i) := by
  unfold row mass
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : r i j
  · simp [Problem.signedNeighbor, firstNeighbors, secondNeighbors, reach, e] <;> ring
  · by_cases p : ∃ k, r i k ∧ r k j
    · have hne : j ≠ i := by
        rintro rfl
        obtain ⟨k, a, b⟩ := p
        exact hr.asymmetric a b
      simp [Problem.signedNeighbor, firstNeighbors, secondNeighbors, reach, e, p, hne]
    · simp [Problem.signedNeighbor, firstNeighbors, secondNeighbors, reach, e, p]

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

theorem new_row {r : V → V → Prop} (hr : IsOriented r)
    {A O : V → Prop} (disj : ∀ i, A i → ¬ O i) (z : V → ℚ) (t : ℚ) :
    row (adj r A O) (weights z t) none = 2 * mass z O - mass z (cover r O) := by
  have ho := oriented hr disj
  have hn : ¬ reach (adj r A O) none none := by
    rintro (e | ⟨k,a,b⟩)
    · exact e
    · exact ho.asymmetric a b
  have he : ¬ adj r A O none none := ho.loopless none
  rw [row_mass ho, split_mass, split_mass, if_neg he, if_neg hn, zero_add, zero_add]
  simp only [reach_ns, adj]

theorem old_row {r : V → V → Prop} (hr : IsOriented r)
    {A O : V → Prop} (disj : ∀ i, A i → ¬ O i) (z : V → ℚ) (t : ℚ) (i : V) :
    row (adj r A O) (weights z t) (some i) =
      if A i then row r z i + t - mass z (fun j => O j ∧ ¬ reach r i j)
      else row r z i - (if ∃ k, r i k ∧ A k then t else 0) := by
  rw [row_mass (oriented hr disj), split_mass, split_mass, row_mass hr]
  simp only [adj, reach_sn, reach_ss]
  by_cases hi : A i
  · have he : mass z (fun j => reach r i j ∨ O j) =
        mass z (reach r i) + mass z (fun j => O j ∧ ¬ reach r i j) := by
      unfold mass
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : reach r i j <;> simp [h]
    simp only [hi, true_or, true_and, if_true, he]
    ring
  · simp only [hi, false_or, false_and, or_false, if_false, zero_add]
    ring

inductive Forced (r : V → V → Prop) (b : V → ℚ) (t : ℚ) : V → Prop
  | seed {i} (hb : b i ≤ 0) : Forced r b t i
  | pred {i k} (hik : r i k) (hb : b i ≤ t) (hk : Forced r b t k) : Forced r b t i

theorem fixed_t_iff {r : V → V → Prop} (hr : IsOriented r)
    (O : V → Prop) (z : V → ℚ) (t : ℚ) (ht : 0 ≤ t) :
    (∃ A : V → Prop, (∀ i, A i → ¬ O i) ∧
      ∀ a, 0 < row (adj r A O) (weights z t) a) ↔
    mass z (cover r O) < 2 * mass z O ∧
      ∀ i, Forced r (row r z) t i →
        ¬ O i ∧ mass z (fun j => O j ∧ ¬ reach r i j) < row r z i + t := by
  classical
  constructor
  · rintro ⟨A, hd, hg⟩
    have forced (i : V) (hi : Forced r (row r z) t i) : A i := by
      induction hi with
      | @seed i hb =>
        by_contra hn
        have h := hg (some i)
        rw [old_row hr hd, if_neg hn] at h
        split at h <;> linarith
      | @pred i k hik hb _ ih =>
        by_contra hn
        have h := hg (some i)
        rw [old_row hr hd, if_neg hn, if_pos ⟨k,hik,ih⟩] at h
        linarith
    have h := hg none
    rw [new_row hr hd] at h
    refine ⟨sub_pos.mp h, fun i hi => ⟨hd i (forced i hi), ?_⟩⟩
    have h := hg (some i)
    rw [old_row hr hd, if_pos (forced i hi)] at h
    exact sub_pos.mp h
  · rintro ⟨hp, hb⟩
    let A := Forced r (row r z) t
    have hd : ∀ i, A i → ¬ O i := fun i hi => (hb i hi).1
    refine ⟨A, hd, ?_⟩
    intro a
    cases a with
    | none =>
      rw [new_row hr hd]
      exact sub_pos.mpr hp
    | some i =>
      rw [old_row hr hd]
      by_cases hi : A i
      · rw [if_pos hi]
        exact sub_pos.mpr (hb i hi).2
      · rw [if_neg hi]
        by_cases he : ∃ k, r i k ∧ A k
        · rw [if_pos he]
          obtain ⟨k,hik,hk⟩ := he
          exact sub_pos.mpr (lt_of_not_ge (fun h => hi (.pred hik h hk)))
        · rw [if_neg he, sub_zero]
          exact lt_of_not_ge (fun h => hi (.seed h))

end FixedBoundaryRepair
```
