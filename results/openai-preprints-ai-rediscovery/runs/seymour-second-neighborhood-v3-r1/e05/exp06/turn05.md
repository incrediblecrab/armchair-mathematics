```lean
namespace CloneRounding

def row {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ) (i : V) : ℤ :=
  ∑ t, M i t * x t

def LeastMass {V : Type} [Fintype V] (M : V → V → ℤ) (x : V → ℤ) : Prop :=
  ∀ y : V → ℤ, (∀ j, 0 < y j) → (∀ i, 0 < row M y i) → (∑ j, x j) ≤ ∑ j, y j

theorem blocking_decrement {V : Type} [Fintype V] {M : V → V → ℤ} {x : V → ℤ}
    (least : LeastMass M x) (d : V → ℤ) (safe : ∀ j, d j < x j)
    (mass : 0 < ∑ j, d j) :
    ∃ i, row M x i ≤ row M d i := by
  classical
  by_contra! h
  have eqn (i : V) : row M (fun j => x j - d j) i = row M x i - row M d i := by
    simp [row, mul_sub, Finset.sum_sub_distrib]
  have le := least (fun j => x j - d j) (fun j => sub_pos.mpr (safe j))
    (fun i => (eqn i).symm ▸ sub_pos.mpr (h i))
  rw [Finset.sum_sub_distrib] at le
  omega

theorem subset_blocker {V : Type} [Fintype V] {M : V → V → ℤ} {x : V → ℤ}
    (least : LeastMass M x) (floor : ∀ j, 2 ≤ x j) (T : Finset V) (hne : T.Nonempty) :
    ∃ i, row M x i ≤ ∑ t ∈ T, M i t := by
  classical
  let d : V → ℤ := fun t => if t ∈ T then 1 else 0
  have safe (j : V) : d j < x j := by
    have := floor j
    dsimp [d]
    split <;> omega
  obtain ⟨a, ha⟩ := hne
  have mass : 0 < ∑ t, d t := Finset.sum_pos'
    (fun t _ => by dsimp [d]; split <;> decide)
    ⟨a, Finset.mem_univ _, by simp [d, ha]⟩
  obtain ⟨i, hi⟩ := blocking_decrement least d safe mass
  refine ⟨i, hi.trans_eq ?_⟩
  calc
    row M d i = ∑ t ∈ Finset.univ.filter (fun t => t ∈ T), M i t := by
      simp only [row, d, Finset.sum_filter, mul_ite, mul_one, mul_zero]
    _ = _ := by simp

theorem halving_identity {V : Type} [Fintype V] (M : V → V → ℤ) (x s : V → ℤ)
    (parity : ∀ j, (x j + s j) % 2 = 0) (a : V) :
    2 * row M (fun j => (x j + s j) / 2) a = row M x a + row M s a := by
  classical
  simp only [row, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have ht : 2 * ((x t + s t) / 2) = x t + s t := by
    have := parity t
    omega
  calc
    2 * (M a t * ((x t + s t) / 2)) = M a t * (2 * ((x t + s t) / 2)) := by ring
    _ = M a t * x t + M a t * s t := by rw [ht, mul_add]

theorem halving_gap_iff {V : Type} [Fintype V] (M : V → V → ℤ) (x s : V → ℤ)
    (parity : ∀ j, (x j + s j) % 2 = 0) :
    (∀ i, 0 < row M (fun j => (x j + s j) / 2) i) ↔
      ∀ i, 2 - row M x i ≤ row M s i := by
  constructor <;> intro h i <;> have := h i <;> have := halving_identity M x s parity i <;> omega

theorem signing_obstruction {V : Type} [Fintype V] [Nonempty V]
    {M : V → V → ℤ} {x : V → ℤ} (least : LeastMass M x)
    (floor : ∀ j, 2 ≤ x j) (s : V → ℤ)
    (box : ∀ j, -1 ≤ s j ∧ s j ≤ 1) (parity : ∀ j, (x j + s j) % 2 = 0) :
    (∃ i, row M s i ≤ -row M x i) ∧ (∃ k, row M x k ≤ row M s k) := by
  classical
  let y (j : V) := (x j + s j) / 2
  let z (j : V) := x j - y j
  have bounds (j : V) : 0 < y j ∧ y j < x j := by
    have hx := floor j
    have hp := parity j
    obtain ⟨hl, hu⟩ := box j
    dsimp [y]
    omega
  have mass (f : V → ℤ) (hf : ∀ j, 0 < f j) : 0 < ∑ j, f j :=
    Finset.sum_pos' (fun j _ => (hf j).le)
      ⟨Classical.choice ‹Nonempty V›, Finset.mem_univ _, hf _⟩
  obtain ⟨k, hk⟩ := blocking_decrement least y (fun j => (bounds j).2)
    (mass y (fun j => (bounds j).1))
  obtain ⟨i, hi⟩ := blocking_decrement least z
    (fun j => sub_lt_self _ (bounds j).1)
    (mass z (fun j => sub_pos.mpr (bounds j).2))
  have hz : row M z i = row M x i - row M y i := by
    simp [row, z, mul_sub, Finset.sum_sub_distrib]
  have bi : 2 * row M y i = row M x i + row M s i := halving_identity M x s parity i
  have bk : 2 * row M y k = row M x k + row M s k := halving_identity M x s parity k
  exact ⟨⟨i, by omega⟩, ⟨k, by omega⟩⟩

end CloneRounding
```
