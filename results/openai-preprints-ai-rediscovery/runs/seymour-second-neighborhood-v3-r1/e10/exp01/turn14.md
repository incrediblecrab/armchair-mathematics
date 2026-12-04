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

def slice (A T : X → X → ℕ) (i j : X) (t : ℕ) : ℤ :=
  2 * (if i ≠ j ∧ t < A i j then (1 : ℤ) else 0) -
      (if i ≠ j ∧ t < T i j then 1 else 0)

theorem threshold_obstruction (A T : X → X → ℕ) (d : X → ℕ)
    (direct : ∀ i j, A i j ≤ T i j)
    (step : ∀ i k j, i ≠ j → 0 < A k j → A i k ≤ T i j)
    (oneway : ∀ i j, i ≠ j → d i < A i j → A j i ≤ d j) :
    ∃ y : X → ℤ, (∀ i, y i = 0 ∨ y i = 1) ∧ (∃ i, 0 < y i) ∧
      ∀ j, (∑ i, y i * slice A T i j (d i)) ≤ 0 := by
  classical
  let r (i j : X) := i ≠ j ∧ d i < A i j
  have hr : IsOriented r :=
    ⟨fun i h => h.1 rfl, fun {_ _} h h' => (oneway _ _ h.1 h.2).not_gt h'.2⟩
  obtain ⟨y, hy, hp, hd⟩ := four_dual r hr
  refine ⟨y, hy, hp, fun j => le_trans (Finset.sum_le_sum fun i _ => ?_) (hd j)⟩
  have hn : 0 ≤ y i := by rcases hy i with h | h <;> simp [h]
  apply mul_le_mul_of_nonneg_left _ hn
  unfold slice
  by_cases h : r i j
  · have ha : i ≠ j ∧ d i < A i j := h
    have ht : i ≠ j ∧ d i < T i j := ⟨h.1, h.2.trans_le (direct i j)⟩
    rw [if_pos ha, if_pos ht]
    simp [signedNeighbor, firstNeighbors, secondNeighbors, h]
  · have ha : ¬ (i ≠ j ∧ d i < A i j) := h
    rw [if_neg ha]
    by_cases hs : j ∈ secondNeighbors r i
    · obtain ⟨hne, _, k, hik, hkj⟩ :
          j ≠ i ∧ ¬ r i j ∧ ∃ k, r i k ∧ r k j := by simpa [secondNeighbors] using hs
      have ht : i ≠ j ∧ d i < T i j :=
        ⟨hne.symm, hik.2.trans_le (step i k j hne.symm ((Nat.zero_le _).trans_lt hkj.2))⟩
      rw [if_pos ht]
      simp [signedNeighbor, firstNeighbors, h, hs]
    · by_cases ht : i ≠ j ∧ d i < T i j <;>
        simp [ht, signedNeighbor, firstNeighbors, h, hs]

private theorem count_levels (i j : X) (B n : ℕ) (h : n ≤ B) :
    (∑ t ∈ Finset.range B, if i ≠ j ∧ t < n then (1 : ℤ) else 0) =
      if i ≠ j then (n : ℤ) else 0 := by
  by_cases hij : i ≠ j
  · have e : (Finset.range B).filter (fun t => i ≠ j ∧ t < n) = Finset.range n := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ht => ht.2.2, fun ht => ⟨ht.trans_le h, hij, ht⟩⟩
    rw [if_pos hij]
    simp only [← Finset.sum_filter, e, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  · simp [hij]

private theorem last_positive (A T : X → X → ℕ) (x : X → ℤ) (hx : ∀ j, 0 ≤ x j)
    (direct : ∀ i j, A i j ≤ T i j) (diag : ∀ i, 2 * A i i ≤ T i i)
    (i : X) (gain : 0 < ∑ j, (2 * (A i j : ℤ) - T i j) * x j) :
    ∃ d : ℕ, (0 < ∑ j, slice A T i j d * x j) ∧
      ∀ t, (0 < ∑ j, slice A T i j t * x j) → t ≤ d := by
  classical
  let B := Finset.univ.sup (T i)
  have hb (j : X) : T i j ≤ B := Finset.le_sup (Finset.mem_univ j)
  have total : (∑ j, (2 * (A i j : ℤ) - T i j) * x j) ≤
      ∑ t ∈ Finset.range B, ∑ j, slice A T i j t * x j := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.sum_mul]
    simp only [slice, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [count_levels i j B _ ((direct i j).trans (hb j)), count_levels i j B _ (hb j)]
    by_cases h : i = j
    · subst j
      have hd : 2 * (A i i : ℤ) ≤ T i i := by exact_mod_cast diag i
      simpa using mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd) (hx i)
    · simp [h]
  let S := (Finset.range B).filter fun t => 0 < ∑ j, slice A T i j t * x j
  have nonempty : S.Nonempty := by
    by_contra hn
    have hle (t : ℕ) (ht : t ∈ Finset.range B) : (∑ j, slice A T i j t * x j) ≤ 0 :=
      le_of_not_gt fun h => hn ⟨t, Finset.mem_filter.mpr ⟨ht, h⟩⟩
    exact (gain.trans_le total).not_ge (Finset.sum_nonpos hle)
  obtain ⟨d, hd, hm⟩ := Finset.exists_max_image S (fun t => t) nonempty
  refine ⟨d, (Finset.mem_filter.mp hd).2, fun t ht => hm t (Finset.mem_filter.mpr ⟨?_, ht⟩)⟩
  apply Finset.mem_range.mpr
  by_contra! h
  have hz (j : X) : slice A T i j t = 0 := by
    have hT := ((hb j).trans h).not_gt
    have hA := ((direct i j).trans ((hb j).trans h)).not_gt
    simp [slice, hT, hA]
  simp [hz] at ht

theorem forced_pair (A T : X → X → ℕ) (x : X → ℤ) (hx : ∀ j, 0 ≤ x j)
    (direct : ∀ i j, A i j ≤ T i j)
    (step : ∀ i k j, i ≠ j → 0 < A k j → A i k ≤ T i j)
    (diag : ∀ i, 2 * A i i ≤ T i i)
    (gain : ∀ i, 0 < ∑ j, (2 * (A i j : ℤ) - T i j) * x j) :
    ∃ i j, i ≠ j ∧ 0 < A i j ∧ 0 < A j i ∧
      (∀ t, A i j ≤ t → (∑ k, slice A T i k t * x k) ≤ 0) ∧
      (∀ t, A j i ≤ t → (∑ k, slice A T j k t * x k) ≤ 0) := by
  classical
  choose d hg hm using fun i => last_positive A T x hx direct diag i (gain i)
  have pair : ∃ i j, i ≠ j ∧ d i < A i j ∧ d j < A j i := by
    by_contra hn
    have one (i j : X) (h : i ≠ j) (hi : d i < A i j) : A j i ≤ d j :=
      le_of_not_gt fun hj => hn ⟨i, j, h, hi, hj⟩
    obtain ⟨y, hy, ⟨k, hk⟩, hd⟩ := threshold_obstruction A T d direct step one
    have yn (i : X) : 0 ≤ y i := by rcases hy i with h | h <;> simp [h]
    have pos : 0 < ∑ i, y i * ∑ j, slice A T i j (d i) * x j :=
      Finset.sum_pos' (fun i _ => mul_nonneg (yn i) (hg i).le)
        ⟨k, Finset.mem_univ _, mul_pos hk (hg k)⟩
    simp_rw [Finset.mul_sum, ← mul_assoc] at pos
    rw [Finset.sum_comm] at pos
    simp_rw [← Finset.sum_mul] at pos
    exact pos.not_ge (Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg (hd j) (hx j))
  obtain ⟨i, j, hij, hi, hj⟩ := pair
  exact ⟨i, j, hij, (Nat.zero_le _).trans_lt hi, (Nat.zero_le _).trans_lt hj,
    fun t ht => le_of_not_gt fun hp => hi.not_ge (ht.trans (hm i t hp)),
    fun t ht => le_of_not_gt fun hp => hj.not_ge (ht.trans (hm j t hp))⟩

end CosetThreshold
```
