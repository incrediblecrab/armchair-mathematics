```lean
namespace TriangleGain

abbrev X := Fin 8

def nbr : X → Finset X :=
  ![{1,3}, {2,5}, {0}, {1,2}, {0,5}, {0,2,3,6}, {1,2,7}, {1,4}]

def arc (a b : X) : Prop := b ∈ nbr a
instance (a b : X) : Decidable (arc a b) := by unfold arc; infer_instance

-- t is the mask of RETAINED triangle vertices. The exterior always survives.
def live (t a : X) : Prop := 3 ≤ a.val ∨ t.val.testBit a.val = true
instance (t a : X) : Decidable (live t a) := by unfold live; infer_instance

def red (t a b : X) : Prop := live t a ∧ live t b ∧ arc a b
instance (t a b : X) : Decidable (red t a b) := by unfold red; infer_instance

def entry {W : Type} [Fintype W] [DecidableEq W] (r : W → W → Prop)
    [DecidableRel r] (a b : W) : ℤ :=
  if r a b then 1 else if b ≠ a ∧ ∃ k, r a k ∧ r k b then -1 else 0

theorem entry_eq {W : Type} [Fintype W] [DecidableEq W] (r : W → W → Prop)
    [DecidableRel r] (a b : W) : entry r a b = signedNeighbor r a b := by
  classical
  by_cases h : r a b
  · simp [entry, signedNeighbor, firstNeighbors, secondNeighbors, h]
  · by_cases e : b ≠ a ∧ ∃ k, r a k ∧ r k b <;>
      simp [entry, signedNeighbor, firstNeighbors, secondNeighbors, h, e]

def M (a b : X) : ℚ := (entry arc a b : ℚ)
def N (t a b : X) : ℚ := (entry (red t) a b : ℚ)

theorem recomputed (t : X) (a b : {v : X // live t v}) :
    N t a.val b.val =
      (signedNeighbor (fun i j : {v : X // live t v} => arc i.val j.val) a b : ℚ) := by
  classical
  have hn : b.val ≠ a.val ↔ b ≠ a :=
    ⟨fun h e => h (congrArg Subtype.val e), fun h e => h (Subtype.ext e)⟩
  have hd : red t a.val b.val ↔ arc a.val b.val := by
    simp [red, a.property, b.property]
  have he : (∃ k : X, red t a.val k ∧ red t k b.val) ↔
      ∃ k : {v : X // live t v}, arc a.val k.val ∧ arc k.val b.val := by
    constructor
    · rintro ⟨k, h₁, h₂⟩
      exact ⟨⟨k, h₁.2.1⟩, h₁.2.2, h₂.2.2⟩
    · rintro ⟨k, h₁, h₂⟩
      exact ⟨k.val, ⟨a.property, k.property, h₁⟩, ⟨k.property, b.property, h₂⟩⟩
  rw [← entry_eq (fun i j : {v : X // live t v} => arc i.val j.val) a b]
  simp only [N, entry, hd, hn, he]

def price : X → ℚ := ![6,3,11,0,0,0,0,0]

def mult : X → X → ℚ :=
  ![![0,0,0,0,0,0,0,0],
    ![18,0,0,9,33,0,0,26],
    ![0,13,0,0,11,9,0,0],
    ![18,23,0,0,24,14,0,8],
    ![0,0,4,0,28,13,0,17],
    ![11,0,4,13,41,15,0,41],
    ![0,13,0,0,11,9,0,0],
    ![0,0,0,0,0,0,0,0]]

def score (t i : X) : ℚ := (∑ j, M i j * price j) + ∑ j, N t i j * mult t j
def proper (t : X) : Prop := t ≠ 0 ∧ t ≠ 7

theorem oriented_triangle :
    IsOriented arc ∧ arc 0 1 ∧ arc 1 2 ∧ arc 2 0 := by
  exact ⟨⟨by decide, fun {a b} => (by decide : ∀ i j, arc i j → ¬ arc j i) a b⟩,
    by decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cert :
    (∀ j, 0 ≤ price j) ∧ (∀ j : X, ¬ j.val < 3 → price j = 0) ∧
    (∀ t j, 0 ≤ mult t j) ∧ (∀ t i, t ≠ 0 → t ≠ 7 → live t i → 1 ≤ score t i) := by
  decide

def Admits (allow : X → Prop) : Prop :=
  ∃ y : X → X → ℚ,
    (∀ t i, 0 ≤ y t i) ∧ (∀ t i, ¬ (allow t ∧ live t i) → y t i = 0) ∧
    (∑ t, ∑ i, y t i) = 1 ∧
    (∀ t j, (∑ i, y t i * N t i j) ≤ 0) ∧
    (∀ j : X, j.val < 3 → (∑ t, ∑ i, y t i * M i j) ≤ 0)

private theorem transpose_sum (f : X → X → ℚ) (u v : X → ℚ) :
    (∑ i, u i * ∑ j, f i j * v j) = ∑ j, (∑ i, u i * f i j) * v j := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem proper_infeasible : ¬ Admits proper := by
  rintro ⟨y, hy, hs, hm, hl, hr⟩
  obtain ⟨hp, hz, hq, hc⟩ := cert
  have lower : 1 ≤ ∑ t, ∑ i, y t i * score t i := by
    rw [← hm]
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro i _
    by_cases h : proper t ∧ live t i
    · simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hc t i h.1.1 h.1.2 h.2) (hy t i)
    · simp [hs t i h]
  have localLe (t : X) : (∑ i, y t i * ∑ j, N t i j * mult t j) ≤ 0 := by
    rw [transpose_sum]
    exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hl t j) (hq t j)
  have globLe : (∑ t, ∑ i, y t i * ∑ j, M i j * price j) ≤ 0 := calc
    _ = ∑ t, ∑ j, (∑ i, y t i * M i j) * price j :=
      Finset.sum_congr rfl fun t _ => transpose_sum M (y t) price
    _ = ∑ j, (∑ t, ∑ i, y t i * M i j) * price j := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      by_cases hj : j.val < 3
      · exact mul_nonpos_of_nonpos_of_nonneg (hr j hj) (hp j)
      · simp [hz j hj]
  simp only [score, mul_add, Finset.sum_add_distrib] at lower
  linarith [Finset.sum_nonpos (s := (Finset.univ : Finset X)) (fun t _ => localLe t)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem full_feasible : Admits (fun t => t ≠ 7) := by
  refine ⟨fun t i => if t = 0 ∧ 4 ≤ i.val then 1/4 else 0, ?_⟩
  decide

end TriangleGain
```
