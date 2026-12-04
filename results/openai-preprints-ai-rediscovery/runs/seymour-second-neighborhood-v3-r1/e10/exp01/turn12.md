```lean
namespace CosetThreshold

open _root_.Problem.Problem

abbrev X := Fin 4
abbrev Code := Fin 6 → Fin 3

def slot (a b : X) : Fin 6 :=
  if a = 0 then (if b = 1 then 0 else if b = 2 then 1 else 2)
  else if a = 1 then (if b = 2 then 3 else 4) else 5

def lo : Fin 6 → X := ![0,0,0,1,1,2]
def hi : Fin 6 → X := ![1,2,3,2,3,3]

private theorem ends : ∀ a b : X, a < b → lo (slot a b) = a ∧ hi (slot a b) = b := by
  decide

def edge (c : Code) (a b : X) : Prop :=
  (a < b ∧ c (slot a b) = 1) ∨ (b < a ∧ c (slot b a) = 2)

instance (c : Code) (a b : X) : Decidable (edge c a b) := by
  unfold edge
  infer_instance

noncomputable def encode (r : X → X → Prop) (t : Fin 6) : Fin 3 := by
  classical
  exact if r (lo t) (hi t) then 1 else if r (hi t) (lo t) then 2 else 0

private theorem encoded (r : X → X → Prop) (hr : IsOriented r) (a b : X) :
    edge (encode r) a b ↔ r a b := by
  classical
  rcases lt_trichotomy a b with h | h | h
  · obtain ⟨hl, hh⟩ := ends a b h
    by_cases hab : r a b <;> by_cases hba : r b a <;>
      simp [edge, h, not_lt_of_ge h.le, encode, hl, hh, hab, hba]
  · subst b
    simp [edge, hr.loopless]
  · obtain ⟨hl, hh⟩ := ends b a h
    by_cases hab : r a b
    · have hba := hr.asymmetric hab
      simp [edge, h, not_lt_of_ge h.le, encode, hl, hh, hab, hba]
    · by_cases hba : r b a <;>
        simp [edge, h, not_lt_of_ge h.le, encode, hl, hh, hab, hba]

def entry (c : Code) (a b : X) : ℤ :=
  if edge c a b then 1 else
    if b ≠ a ∧ ∃ k : X, edge c a k ∧ edge c k b then -1 else 0

private theorem entry_correct (r : X → X → Prop) (hr : IsOriented r) (a b : X) :
    entry (encode r) a b = signedNeighbor r a b := by
  classical
  by_cases h : r a b <;> by_cases hp : b ≠ a ∧ ∃ k, r a k ∧ r k b <;>
    simp [entry, encoded r hr, signedNeighbor, firstNeighbors, secondNeighbors, h, hp]

def weight (s : Fin 16) (a : X) : ℤ :=
  if s.val.testBit a.val then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem table : ∀ a b c d e f : Fin 3, ∃ s : Fin 16,
    (∃ i : X, 0 < weight s i) ∧
    ∀ j : X, (∑ i : X, weight s i * entry ![a,b,c,d,e,f] i j) ≤ 0 := by
  decide

theorem four_dual (r : X → X → Prop) (hr : IsOriented r) :
    ∃ y : X → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ (∃ i, 0 < y i) ∧
      ∀ j, (∑ i, y i * signedNeighbor r i j) ≤ 0 := by
  let c := encode r
  have he : ![c 0,c 1,c 2,c 3,c 4,c 5] = c := by
    funext t
    fin_cases t <;> rfl
  obtain ⟨s, hs, hd⟩ := table (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
  rw [he] at hd
  refine ⟨weight s, fun i => ?_, hs, fun j => ?_⟩
  · unfold weight
    split <;> simp
  · simpa only [c, entry_correct r hr] using hd j

theorem threshold_obstruction (A T : X → X → ℕ) (d : X → ℕ)
    (direct : ∀ i j, A i j ≤ T i j)
    (step : ∀ i k j, i ≠ j → 0 < A k j → A i k ≤ T i j)
    (oneway : ∀ i j, i ≠ j → d i < A i j → A j i ≤ d j) :
    ∃ y : X → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ (∃ i, 0 < y i) ∧
      ∀ j, (∑ i, y i *
        (2 * (if i ≠ j ∧ d i < A i j then (1 : ℤ) else 0) -
             (if i ≠ j ∧ d i < T i j then 1 else 0))) ≤ 0 := by
  classical
  let r (i j : X) := i ≠ j ∧ d i < A i j
  have hr : IsOriented r :=
    ⟨fun i h => h.1 rfl, fun {_ _} h h' => (oneway _ _ h.1 h.2).not_gt h'.2⟩
  obtain ⟨y, hy, hp, hd⟩ := four_dual r hr
  refine ⟨y, hy, hp, fun j => le_trans (Finset.sum_le_sum fun i _ => ?_) (hd j)⟩
  have hn : 0 ≤ y i := by rcases hy i with h | h <;> simp [h]
  apply mul_le_mul_of_nonneg_left _ hn
  by_cases h : r i j
  · have ht := h.2.trans_le (direct i j)
    have ha : i ≠ j ∧ d i < A i j := h
    simp [ha, h.1, ht, h, signedNeighbor, firstNeighbors, secondNeighbors]
  · have ha : ¬ (i ≠ j ∧ d i < A i j) := h
    by_cases hs : j ∈ secondNeighbors r i
    · obtain ⟨hne, _, k, hik, hkj⟩ :
          j ≠ i ∧ ¬ r i j ∧ ∃ k, r i k ∧ r k j := by simpa [secondNeighbors] using hs
      have ht := hik.2.trans_le (step i k j hne.symm ((Nat.zero_le _).trans_lt hkj.2))
      simp [ha, hne.symm, ht, signedNeighbor, firstNeighbors, h, hs]
    · by_cases ht : i ≠ j ∧ d i < T i j <;>
        simp [ha, ht, signedNeighbor, firstNeighbors, h, hs]

end CosetThreshold
```
