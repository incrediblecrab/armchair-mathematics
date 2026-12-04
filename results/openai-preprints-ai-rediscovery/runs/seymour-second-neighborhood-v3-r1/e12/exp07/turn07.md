```lean
namespace TriangleGain

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev X := Fin 8

def nbr : X → Finset X :=
  ![{1,3}, {2,5}, {0}, {1,2}, {0,5}, {0,2,3,6}, {1,2,7}, {1,4}]

def arc (a b : X) : Prop := b ∈ nbr a
instance (a b : X) : Decidable (arc a b) := by unfold arc; infer_instance

def live (t a : X) : Prop := 3 ≤ a.val ∨ t.val.testBit a.val = true
instance (t a : X) : Decidable (live t a) := by unfold live; infer_instance

def red (t a b : X) : Prop := live t a ∧ live t b ∧ arc a b
instance (t a b : X) : Decidable (red t a b) := by unfold red; infer_instance

def entry (r : X → X → Prop) [DecidableRel r] (a b : X) : ℤ :=
  if r a b then 1 else if b ≠ a ∧ ∃ k : X, r a k ∧ r k b then -1 else 0

def M := entry arc
def N (t : X) := entry (red t)

theorem original (a b : X) :
    M a b = (if b ∈ firstNeighbors arc a then (1 : ℤ) else 0) -
      (if b ∈ secondNeighbors arc a then 1 else 0) := by
  by_cases h : arc a b <;> by_cases e : b ≠ a ∧ ∃ k, arc a k ∧ arc k b <;>
    simp [M, entry, firstNeighbors, secondNeighbors, h, e]

theorem recomputed (t : X) (a b : {v : X // live t v}) :
    let R := fun i j : {v : X // live t v} => arc i.val j.val
    N t a.val b.val = (if b ∈ firstNeighbors R a then (1 : ℤ) else 0) -
      (if b ∈ secondNeighbors R a then 1 else 0) := by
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
  dsimp only
  simp only [N, entry, hd, hn, he, firstNeighbors, secondNeighbors, Finset.mem_filter,
    Finset.mem_univ, true_and]
  by_cases h : arc a.val b.val <;>
    by_cases e : b ≠ a ∧ ∃ k : {v : X // live t v}, arc a.val k.val ∧ arc k.val b.val <;>
    simp [h, e]

theorem oriented_triangle :
    IsOriented arc ∧ arc 0 1 ∧ arc 1 2 ∧ arc 2 0 := by
  exact ⟨⟨by decide, fun {a b} => (by decide : ∀ i j, arc i j → ¬ arc j i) a b⟩,
    by decide⟩

def price : X → ℤ := ![6,3,11,0,0,0,0,0]

def mult : X → X → ℤ :=
  ![![0,0,0,0,0,0,0,0],
    ![18,0,0,9,33,0,0,26],
    ![0,13,0,0,11,9,0,0],
    ![18,23,0,0,24,14,0,8],
    ![0,0,4,0,28,13,0,17],
    ![11,0,4,13,41,15,0,41],
    ![0,13,0,0,11,9,0,0],
    ![0,0,0,0,0,0,0,0]]

def fast (f : X → ℤ) : ℤ :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7))))))

private theorem fast_spec (f : X → ℤ) : fast f = ∑ j, f j := by
  simp [fast, X, Fin.sum_univ_succ]

def score (t i : X) : ℤ :=
  fast (fun j => M i j * price j) + fast (fun j => N t i j * mult t j)

def proper (t : X) : Prop := t ≠ 0 ∧ t ≠ 7

theorem cert :
    (∀ j, 0 ≤ price j) ∧ (∀ j : X, ¬ j.val < 3 → price j = 0) ∧
    (∀ t j, 0 ≤ mult t j) ∧ (∀ t i, t ≠ 0 → t ≠ 7 → live t i → 1 ≤ score t i) := by
  first | decide | decide +kernel

def z (t i : X) : ℤ := if t = 0 ∧ 4 ≤ i.val then 1 else 0

theorem full_data :
    (∀ t i, 0 ≤ z t i) ∧ (∀ t i, ¬ (t ≠ 7 ∧ live t i) → z t i = 0) ∧
    fast (fun t => fast (z t)) = 4 ∧
    (∀ t j, fast (fun i => z t i * N t i j) = 0) ∧
    (∀ j, fast (fun t => fast (fun i => z t i * M i j)) = if j = 5 then -1 else 0) := by
  first | decide | decide +kernel

def Admits (allow : X → Prop) : Prop :=
  ∃ y : X → X → ℚ,
    (∀ t i, 0 ≤ y t i) ∧ (∀ t i, ¬ (allow t ∧ live t i) → y t i = 0) ∧
    (∑ t, ∑ i, y t i) = 1 ∧
    (∀ t j, (∑ i, y t i * (N t i j : ℚ)) ≤ 0) ∧
    (∀ j : X, j.val < 3 → (∑ t, ∑ i, y t i * (M i j : ℚ)) ≤ 0)

private theorem transpose_sum (f : X → X → ℚ) (u v : X → ℚ) :
    (∑ i, u i * ∑ j, f i j * v j) = ∑ j, (∑ i, u i * f i j) * v j := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem proper_infeasible : ¬ Admits proper := by
  rintro ⟨y, hy, hs, hm, hl, hr⟩
  obtain ⟨hp, hz, hq, hc⟩ := cert
  let c (t i : X) : ℚ := (∑ j, (M i j : ℚ) * (price j : ℚ)) +
    ∑ j, (N t i j : ℚ) * (mult t j : ℚ)
  have lower : 1 ≤ ∑ t, ∑ i, y t i * c t i := by
    rw [← hm]
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro i _
    by_cases h : proper t ∧ live t i
    · have h₁ : (1 : ℚ) ≤ (score t i : ℚ) := by exact_mod_cast hc t i h.1.1 h.1.2 h.2
      have h₂ : (1 : ℚ) ≤ c t i := by
        simpa only [score, fast_spec, Int.cast_add, Int.cast_sum, Int.cast_mul, c] using h₁
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h₂ (hy t i)
    · simp [hs t i h]
  have localLe (t : X) : (∑ i, y t i * ∑ j, (N t i j : ℚ) * (mult t j : ℚ)) ≤ 0 := by
    rw [transpose_sum]
    exact Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg (hl t j) (by exact_mod_cast hq t j)
  have globLe : (∑ t, ∑ i, y t i * ∑ j, (M i j : ℚ) * (price j : ℚ)) ≤ 0 := calc
    _ = ∑ t, ∑ j, (∑ i, y t i * (M i j : ℚ)) * (price j : ℚ) :=
      Finset.sum_congr rfl fun t _ =>
        transpose_sum (fun i j => (M i j : ℚ)) (y t) (fun j => (price j : ℚ))
    _ = ∑ j, (∑ t, ∑ i, y t i * (M i j : ℚ)) * (price j : ℚ) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      by_cases hj : j.val < 3
      · exact mul_nonpos_of_nonpos_of_nonneg (hr j hj) (by exact_mod_cast hp j)
      · simp [hz j hj]
  simp only [c, mul_add, Finset.sum_add_distrib] at lower
  linarith [Finset.sum_nonpos (s := (Finset.univ : Finset X)) (fun t _ => localLe t)]

theorem full_feasible : Admits (fun t => t ≠ 7) := by
  obtain ⟨hy, hs, hm, hl, hr⟩ := full_data
  let u (t i : X) : ℚ := (z t i : ℚ)
  have hm' : (∑ t, ∑ i, u t i) = 4 := by
    simpa only [fast_spec, Int.cast_sum, Int.cast_ofNat, u] using
      congrArg (fun k : ℤ => (k : ℚ)) hm
  refine ⟨fun t i => (1/4 : ℚ) * u t i, ?_, ?_, ?_, ?_, ?_⟩
  · intro t i
    exact mul_nonneg (by norm_num) (by dsimp only [u]; exact_mod_cast hy t i)
  · intro t i h
    simp [u, hs t i h]
  · simp only [← Finset.mul_sum, hm'] <;> norm_num
  · intro t j
    have h : (∑ i, u t i * (N t i j : ℚ)) = 0 := by
      simpa only [fast_spec, Int.cast_sum, Int.cast_mul, Int.cast_zero, u] using
        congrArg (fun k : ℤ => (k : ℚ)) (hl t j)
    simp only [mul_assoc, ← Finset.mul_sum, h, mul_zero, le_refl]
  · intro j hj
    have ne : j ≠ 5 := by intro e; subst j; decide at hj
    have h := hr j
    rw [if_neg ne] at h
    have h' : (∑ t, ∑ i, u t i * (M i j : ℚ)) = 0 := by
      simpa only [fast_spec, Int.cast_sum, Int.cast_mul, Int.cast_zero, u] using
        congrArg (fun k : ℤ => (k : ℚ)) h
    simp only [mul_assoc, ← Finset.mul_sum, h', mul_zero, le_refl]

end TriangleGain
```
