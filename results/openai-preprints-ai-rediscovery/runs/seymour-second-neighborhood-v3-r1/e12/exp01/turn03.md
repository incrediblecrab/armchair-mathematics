```lean
namespace BoundaryHall

variable {V : Type} [Fintype V]
attribute [local instance] Classical.propDecidable

def reaches (r : V → V → Prop) (A : Finset V) (i j : V) : Prop :=
  r i j ∨ ∃ k ∈ A, r i k ∧ r k j

private theorem to_old {r : V → V → Prop} {A : Finset V} {i j : V}
    (h : reaches r A i j) : reaches r Finset.univ i j := by
  rcases h with ha | ⟨k, _, hk, hj⟩
  · exact Or.inl ha
  · exact Or.inr ⟨k, Finset.mem_univ _, hk, hj⟩

noncomputable def mass (z : V → ℚ) (A : Finset V) (p : V → Prop) : ℚ :=
  ∑ j ∈ A, if p j then z j else 0

noncomputable def gap (r : V → V → Prop) (z : V → ℚ) (A : Finset V) (i : V) : ℚ :=
  2 * mass z A (r i) - mass z A (reaches r A i)

noncomputable def loss (r : V → V → Prop) (z : V → ℚ) (H : Finset V) (i : V) : ℚ :=
  mass z H (fun j => reaches r Finset.univ i j ∧ ¬ reaches r H i j)

private theorem split_mass (z : V → ℚ) (H : Finset V) (v : V)
    (hv : v ∉ H) (hz : ∀ j, j ∉ H → j ≠ v → z j = 0) (p : V → Prop) :
    mass z Finset.univ p = mass z H p + (if p v then z v else 0) := by
  classical
  have he : mass z (insert v H) p = mass z Finset.univ p := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hn : j ∉ H := fun h => hj (Finset.mem_insert_of_mem h)
    have hne : j ≠ v := by
      rintro rfl
      exact hj (Finset.mem_insert_self _ _)
    simp [hz j hn hne]
  rw [← he]
  simp [mass, hv, add_comm]

theorem balance (r : V → V → Prop) (z : V → ℚ) (H : Finset V) (v : V)
    (hv : v ∉ H) (hz : ∀ j, j ∉ H → j ≠ v → z j = 0) (i : V) :
    gap r z H i + (2 * (if r i v then z v else 0) -
        (if reaches r Finset.univ i v then z v else 0)) =
      gap r z Finset.univ i + loss r z H i := by
  have he : mass z H (reaches r Finset.univ i) =
      mass z H (reaches r H i) + loss r z H i := by
    unfold loss mass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hn : reaches r H i j
    · simp [hn, to_old hn]
    · by_cases ho : reaches r Finset.univ i j <;> simp [hn, ho]
  unfold gap
  rw [split_mass z H v hv hz (r i), split_mass z H v hv hz (reaches r Finset.univ i), he]
  ring

inductive Forced (r : V → V → Prop) (H : Finset V) (b : V → ℚ) (t : ℚ) : V → Prop
  | seed {i} (hi : i ∈ H) (hb : b i ≤ 0) : Forced r H b t i
  | pred {i j} (hi : i ∈ H) (hij : r i j) (hb : b i ≤ t)
      (hj : Forced r H b t j) : Forced r H b t i

theorem forced_predecessor (r : V → V → Prop) (z : V → ℚ) (H : Finset V)
    (v : V) (m : ℚ) (hm : 0 < m) (hn : ∀ j, 0 ≤ z j)
    (hv : v ∉ H) (hz : ∀ j, j ∉ H → j ≠ v → z j = 0)
    (unit : ∀ i ∈ H, gap r z Finset.univ i = m) (i : V)
    (hi : Forced r H (gap r z H) (z v) i) : r i v := by
  have eqn (k : V) (hk : k ∈ H) := balance r z H v hv hz k
  have hl (k : V) : 0 ≤ loss r z H k := by
    unfold loss mass
    exact Finset.sum_nonneg fun j _ => by split <;> first | exact hn j | exact le_rfl
  induction hi with
  | @seed k hk hb =>
    by_contra h
    have he := eqn k hk
    rw [unit k hk] at he
    by_cases hp : reaches r Finset.univ k v <;> simp [h, hp] at he <;>
      linarith [hn v, hl k]
  | @pred k j hk hkj hb _ ih =>
    by_contra h
    have hp : reaches r Finset.univ k v := Or.inr ⟨j, Finset.mem_univ _, hkj, ih⟩
    have he := eqn k hk
    rw [unit k hk] at he
    simp [h, hp] at he
    linarith [hl k]

/-- At a forced incoming row the old-reach leakage is the only debit:
deleted paths to targets not owned by the replacement are a credit. -/
theorem leakage_identity (r : V → V → Prop) (z : V → ℚ) (H : Finset V)
    (v i : V) (O : V → Prop) (hv : v ∉ H)
    (hz : ∀ j, j ∉ H → j ≠ v → z j = 0) (hi : r i v) :
    gap r z H i + z v - mass z H (fun j => O j ∧ ¬ reaches r H i j) =
      gap r z Finset.univ i +
        mass z H (fun j => reaches r Finset.univ i j ∧ ¬ reaches r H i j ∧ ¬ O j) -
        mass z H (fun j => O j ∧ ¬ reaches r Finset.univ i j) := by
  have hp : reaches r Finset.univ i v := Or.inl hi
  have he := balance r z H v hv hz i
  simp only [if_pos hi, if_pos hp] at he
  have hs : loss r z H i - mass z H (fun j => O j ∧ ¬ reaches r H i j) =
      mass z H (fun j => reaches r Finset.univ i j ∧ ¬ reaches r H i j ∧ ¬ O j) -
      mass z H (fun j => O j ∧ ¬ reaches r Finset.univ i j) := by
    unfold loss mass
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hn : reaches r H i j
    · simp [hn, to_old hn]
    · by_cases ho : reaches r Finset.univ i j <;> by_cases ow : O j <;>
        simp [hn, ho, ow]
  linarith

end BoundaryHall
```
