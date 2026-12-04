```lean
namespace PairRepair

open _root_.Problem.Problem
open _root_.Problem.Problem.InsertionRefit

attribute [local instance] Classical.propDecidable
variable {V : Type}

def repair (r : V → V → Prop) (I O : Finset V) : Option V → Option V → Prop
  | none, none => False
  | some i, none => i ∈ I
  | none, some j => j ∈ O
  | some i, some j => r i j

theorem oriented {r : V → V → Prop} {I O : Finset V}
    (hr : IsOriented r) (hd : Disjoint I O) : IsOriented (repair r I O) := by
  constructor
  · intro a
    cases a with
    | none => exact fun h => h
    | some i => exact hr.loopless i
  · intro a b hab hba
    cases a with
    | none =>
      cases b with
      | none => exact hab
      | some j => exact Finset.disjoint_left.mp hd hba hab
    | some i =>
      cases b with
      | none => exact Finset.disjoint_left.mp hd hab hba
      | some j => exact hr.asymmetric hab hba

def touches (r : V → V → Prop) (I : Finset V) (i : V) : Prop :=
  ∃ k, r i k ∧ k ∈ I

noncomputable def extra (r : V → V → Prop) (O : Finset V) (i : V) : Finset V :=
  O.filter fun j => ¬ reached r i j

theorem reach_old_old (r : V → V → Prop) (I O : Finset V) (i j : V) :
    reached (repair r I O) (some i) (some j) ↔ reached r i j ∨ i ∈ I ∧ j ∈ O := by
  constructor
  · rintro (h | ⟨k, hik, hkj⟩)
    · exact Or.inl (Or.inl h)
    · cases k with
      | none => exact Or.inr ⟨hik, hkj⟩
      | some k => exact Or.inl (Or.inr ⟨k, hik, hkj⟩)
  · rintro ((h | ⟨k, hik, hkj⟩) | ⟨hi, hj⟩)
    · exact Or.inl h
    · exact Or.inr ⟨some k, hik, hkj⟩
    · exact Or.inr ⟨none, hi, hj⟩

theorem reach_old_new (r : V → V → Prop) (I O : Finset V) (i : V) :
    reached (repair r I O) (some i) none ↔ i ∈ I ∨ touches r I i := by
  constructor
  · rintro (h | ⟨k, hik, hk⟩)
    · exact Or.inl h
    · cases k with
      | none => exact False.elim hk
      | some k => exact Or.inr ⟨k, hik, hk⟩
  · rintro (h | ⟨k, hik, hk⟩)
    · exact Or.inl h
    · exact Or.inr ⟨some k, hik, hk⟩

theorem reach_new_old [Fintype V] (r : V → V → Prop) (I O : Finset V) (j : V) :
    reached (repair r I O) none (some j) ↔ j ∈ PrivateCut.cover r O := by
  classical
  simp only [PrivateCut.cover, Finset.mem_union, Finset.mem_biUnion,
    firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨k, hk, hkj⟩)
    · exact Or.inl h
    · cases k with
      | none => exact False.elim hk
      | some k => exact Or.inr ⟨k, hk, hkj⟩
  · rintro (h | ⟨k, hk, hkj⟩)
    · exact Or.inl h
    · exact Or.inr ⟨some k, hk, hkj⟩

private theorem signed_reach {X : Type} [Fintype X] {s : X → X → Prop}
    (hs : IsOriented s) (a b : X) :
    signedNeighbor s a b = 2 * (if s a b then (1 : ℤ) else 0) -
      (if reached s a b then 1 else 0) := by
  by_cases h : s a b
  · simp [signedNeighbor, firstNeighbors, secondNeighbors, reached, h]
  · by_cases hp : ∃ k, s a k ∧ s k b
    · have hne : b ≠ a := by
        rintro rfl
        obtain ⟨k, hak, hka⟩ := hp
        exact hs.asymmetric hak hka
      simp [signedNeighbor, firstNeighbors, secondNeighbors, reached, h, hp, hne]
    · simp [signedNeighbor, firstNeighbors, secondNeighbors, reached, h, hp]

variable [Fintype V] {r : V → V → Prop} {I O : Finset V}

theorem old_old (hr : IsOriented r) (hd : Disjoint I O) (i j : V) :
    signedNeighbor (repair r I O) (some i) (some j) =
      if i ∈ I then signedNeighbor r i j - (if j ∈ extra r O i then 1 else 0)
      else signedNeighbor r i j := by
  simp only [signed_reach (oriented hr hd), signed_reach hr, reach_old_old, repair,
    extra, Finset.mem_filter]
  by_cases h : reached r i j <;> by_cases hi : i ∈ I <;> by_cases hj : j ∈ O <;>
    by_cases ha : r i j <;> simp [h, hi, hj, ha]

theorem old_new (hr : IsOriented r) (hd : Disjoint I O) (i : V) :
    signedNeighbor (repair r I O) (some i) none =
      if i ∈ I then 1 else if touches r I i then -1 else 0 := by
  simp only [signed_reach (oriented hr hd), reach_old_new, repair]
  by_cases hi : i ∈ I <;> by_cases ht : touches r I i <;> simp [hi, ht]

theorem new_old (hr : IsOriented r) (hd : Disjoint I O) (j : V) :
    signedNeighbor (repair r I O) none (some j) =
      2 * (if j ∈ O then (1 : ℤ) else 0) -
        (if j ∈ PrivateCut.cover r O then 1 else 0) := by
  by_cases hj : j ∈ O <;> by_cases hk : j ∈ PrivateCut.cover r O <;>
    simp [signed_reach (oriented hr hd), reach_new_old, repair, hj, hk]

theorem new_new : signedNeighbor (repair r I O) none none = 0 := by
  have hf : none ∉ firstNeighbors (repair r I O) none := by
    intro h
    simp only [firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h
  have hs : none ∉ secondNeighbors (repair r I O) none := by
    intro h
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.1 rfl
  simp [signedNeighbor, hf, hs]

noncomputable def gap {X : Type} [Fintype X] (s : X → X → Prop) (w : X → ℚ)
    (a : X) : ℚ := ∑ b, (signedNeighbor s a b : ℚ) * w b

def weight (w : V → ℚ) (t : ℚ) : Option V → ℚ
  | none => t
  | some j => w j

private theorem indicator (s : Finset V) (w : V → ℚ) :
    (∑ j : V, if j ∈ s then w j else 0) = s.sum w := by
  classical
  have hf : Finset.univ.filter (fun j => j ∈ s) = s := by ext j; simp
  rw [← Finset.sum_filter, hf]

theorem exterior_gap (hr : IsOriented r) (hd : Disjoint I O)
    (w : V → ℚ) (t : ℚ) (i : V) :
    gap (repair r I O) (weight w t) (some i) =
      if i ∈ I then gap r w i + t - (extra r O i).sum w
      else if touches r I i then gap r w i - t else gap r w i := by
  classical
  by_cases hi : i ∈ I
  · have term (j : V) :
        (signedNeighbor (repair r I O) (some i) (some j) : ℚ) * w j =
        (signedNeighbor r i j : ℚ) * w j - (if j ∈ extra r O i then w j else 0) := by
      by_cases hj : j ∈ extra r O i <;> simp [old_old hr hd, hi, hj, sub_mul]
    unfold gap
    rw [Fintype.sum_option]
    simp only [weight, old_new hr hd, if_pos hi, Int.cast_one, one_mul, term,
      Finset.sum_sub_distrib, indicator]
    ring
  · by_cases hh : touches r I i <;>
      simp [gap, Fintype.sum_option, weight, old_old hr hd, old_new hr hd, hi, hh] <;> ring

theorem replacement_gap (hr : IsOriented r) (hd : Disjoint I O)
    (w : V → ℚ) (t : ℚ) :
    gap (repair r I O) (weight w t) none = 2 * O.sum w - (PrivateCut.cover r O).sum w := by
  classical
  have term (j : V) :
      (signedNeighbor (repair r I O) none (some j) : ℚ) * w j =
        2 * (if j ∈ O then w j else 0) -
          (if j ∈ PrivateCut.cover r O then w j else 0) := by
    by_cases hj : j ∈ O <;> by_cases hk : j ∈ PrivateCut.cover r O <;>
      simp [new_old hr hd, hj, hk] <;> ring
  unfold gap
  rw [Fintype.sum_option]
  simp only [weight, new_new, Int.cast_zero, zero_mul, zero_add, term,
    Finset.sum_sub_distrib, ← Finset.mul_sum, indicator]

inductive Forced (r : V → V → Prop) (b : V → ℚ) (t : ℚ) : V → Prop
  | seed {i} : b i ≤ 0 → Forced r b t i
  | step {i j} : b i ≤ t → r i j → Forced r b t j → Forced r b t i

noncomputable def leastIn (r : V → V → Prop) (b : V → ℚ) (t : ℚ) : Finset V :=
  Finset.univ.filter (Forced r b t)

theorem mem_least (b : V → ℚ) (t : ℚ) (i : V) :
    i ∈ leastIn r b t ↔ Forced r b t i := by simp [leastIn]

def ExteriorOK (r : V → V → Prop) (b w : V → ℚ) (t : ℚ) (I O : Finset V) : Prop :=
  (∀ i ∈ I, (extra r O i).sum w < b i + t) ∧
  ∀ i, i ∉ I → 0 < b i ∧ (touches r I i → t < b i)

theorem outside (b : V → ℚ) (t : ℚ) {i : V} (hi : i ∉ leastIn r b t) :
    0 < b i ∧ (touches r (leastIn r b t) i → t < b i) := by
  have hn : ¬ Forced r b t i := fun h => hi ((mem_least b t i).mpr h)
  refine ⟨lt_of_not_ge (fun hb => hn (.seed hb)), ?_⟩
  rintro ⟨j, hij, hj⟩
  exact lt_of_not_ge (fun hb => hn (.step hb hij ((mem_least b t j).mp hj)))

theorem shrink (b w : V → ℚ) (t : ℚ) (ok : ExteriorOK r b w t I O)
    (hd : Disjoint I O) :
    leastIn r b t ⊆ I ∧ Disjoint (leastIn r b t) O ∧
      ExteriorOK r b w t (leastIn r b t) O := by
  classical
  have aux (i : V) (h : Forced r b t i) : i ∈ I := by
    induction h with
    | seed hb =>
      by_contra hn
      exact (not_lt_of_ge hb) (ok.2 _ hn).1
    | step hb hij _ ih =>
      by_contra hn
      exact (not_lt_of_ge hb) ((ok.2 _ hn).2 ⟨_, hij, ih⟩)
  have sub : leastIn r b t ⊆ I := fun i hi => aux i ((mem_least b t i).mp hi)
  refine ⟨sub, ?_, fun i hi => ok.1 i (sub hi), fun _ hi => outside b t hi⟩
  rw [Finset.disjoint_left]
  intro j hj ho
  exact Finset.disjoint_left.mp hd (sub hj) ho

theorem strict_iff (hr : IsOriented r) (hd : Disjoint I O)
    (w : V → ℚ) (t : ℚ) (ht : 0 < t) :
    (∀ a, 0 < gap (repair r I O) (weight w t) a) ↔
      ExteriorOK r (gap r w) w t I O ∧ (PrivateCut.cover r O).sum w < 2 * O.sum w := by
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      have hv := h (some i)
      simpa only [exterior_gap hr hd, if_pos hi, sub_pos] using hv
    · intro i hi
      have hv := h (some i)
      by_cases hh : touches r I i
      · simp only [exterior_gap hr hd, if_neg hi, if_pos hh, sub_pos] at hv
        exact ⟨ht.trans hv, fun _ => hv⟩
      · simp only [exterior_gap hr hd, if_neg hi, if_neg hh] at hv
        exact ⟨hv, fun hhit => (hh hhit).elim⟩
    · simpa only [replacement_gap hr hd, sub_pos] using h none
  · rintro ⟨ok, gain⟩ a
    cases a with
    | none => simpa only [replacement_gap hr hd, sub_pos] using gain
    | some i =>
      rw [exterior_gap hr hd]
      by_cases hi : i ∈ I
      · simpa only [if_pos hi, sub_pos] using ok.1 i hi
      · obtain ⟨hb, hbt⟩ := ok.2 i hi
        by_cases hh : touches r I i
        · simpa only [if_neg hi, if_pos hh, sub_pos] using hbt hh
        · simpa only [if_neg hi, if_neg hh] using hb

theorem fixed_weight_test (hr : IsOriented r) (w : V → ℚ) (t : ℚ) (ht : 0 < t)
    (O : Finset V) :
    (∃ J, Disjoint J O ∧ ∀ a, 0 < gap (repair r J O) (weight w t) a) ↔
      Disjoint (leastIn r (gap r w) t) O ∧
      (∀ i ∈ leastIn r (gap r w) t, (extra r O i).sum w < gap r w i + t) ∧
      (PrivateCut.cover r O).sum w < 2 * O.sum w := by
  constructor
  · rintro ⟨J, d, h⟩
    obtain ⟨ok, gain⟩ := (strict_iff hr d w t ht).mp h
    obtain ⟨_, d', ok'⟩ := shrink (gap r w) w t ok d
    exact ⟨d', ok'.1, gain⟩
  · rintro ⟨d, budget, gain⟩
    exact ⟨leastIn r (gap r w) t, d, (strict_iff hr d w t ht).mpr
      ⟨⟨budget, fun _ hi => outside (gap r w) t hi⟩, gain⟩⟩

end PairRepair
```
