```lean
def flowCovered {V : Type} [Fintype V] (y : V → ℕ) (p q : V → Prop) : Prop := by
  classical
  exact (∑ i, if p i then y i else 0) ≤ ∑ i, if q i then y i else 0

private theorem flowCovered_weaken {V : Type} [Fintype V] {y : V → ℕ}
    {p q p' q' : V → Prop} (h : flowCovered y p q)
    (hp : ∀ i, p' i → p i) (hq : ∀ i, q i → q' i) : flowCovered y p' q' := by
  classical
  have mono {s t : V → Prop} (hst : ∀ i, s i → t i) :
      (∑ i, if s i then y i else 0) ≤ ∑ i, if t i then y i else 0 := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : s i
    · simp [hi, hst i hi]
    · simp [hi]
  exact ((mono hp).trans h).trans (mono hq)

private def flowProbe {V : Type} (r : V → V → Prop) (D : Finset V) :
    V ⊕ Unit → V ⊕ Unit → Prop
  | .inl i, .inl j => r i j
  | .inl i, .inr _ => i ∈ D
  | .inr _, _ => False

private theorem flowProbe_oriented {V : Type} {r : V → V → Prop}
    (hr : IsOriented r) (D : Finset V) : IsOriented (flowProbe r D) := by
  constructor
  · intro x
    cases x with
    | inl i => exact hr.loopless i
    | inr u => exact id
  · intro x z hxz
    cases x <;> cases z
    · exact hr.asymmetric hxz
    · exact id
    · exact False.elim hxz
    · exact False.elim hxz

theorem flowBall_exact_completion_test {V : Type} [Fintype V]
    (r : V → V → Prop) (hr : IsOriented r) (B : Finset V) (y : V → ℕ) :
    ((∀ k, flowCovered y (fun i => r i k) (fun i => k ∈ secondNeighbors r i)) ∧
     (∀ D : Finset V, D ⊆ B → flowCovered y (fun i => i ∈ D)
       (fun i => i ∉ D ∧ ∃ j ∈ D, r i j))) ↔
    (∀ (W : Type) [Fintype W] (s : V ⊕ W → V ⊕ W → Prop), IsOriented s →
      (∀ i j, s (.inl i) (.inl j) ↔ r i j) →
      (∀ i (t : W), s (.inl i) (.inr t) → i ∈ B) →
      ∀ z, flowCovered y (fun i => s (.inl i) z)
        (fun i => z ∈ secondNeighbors s (.inl i))) := by
  classical
  constructor
  · intro h W _ s _ hbase hboundary z
    cases z with
    | inl k =>
      apply flowCovered_weaken (h.1 k)
      · exact fun i hi => (hbase i k).1 hi
      · intro i hi
        obtain ⟨hne, hn, j, hij, hjk⟩ := (template_mem_secondNeighbors r i k).1 hi
        exact (template_mem_secondNeighbors s _ _).2
          ⟨fun e => hne (Sum.inl.inj e), fun e => hn ((hbase i k).1 e),
           .inl j, (hbase i j).2 hij, (hbase j k).2 hjk⟩
    | inr t =>
      let D := Finset.univ.filter (fun i => s (.inl i) (.inr t))
      have hd (i : V) : i ∈ D ↔ s (.inl i) (.inr t) := by simp [D]
      have hD : D ⊆ B := fun i hi => hboundary i t ((hd i).1 hi)
      apply flowCovered_weaken (h.2 D hD)
      · exact fun i hi => (hd i).2 hi
      · rintro i ⟨hi, j, hj, hij⟩
        exact (template_mem_secondNeighbors s _ _).2
          ⟨by simp, fun e => hi ((hd i).2 e), .inl j, (hbase i j).2 hij, (hd j).1 hj⟩
  · intro h
    have test (D : Finset V) (hD : D ⊆ B) (z : V ⊕ Unit) :
        flowCovered y (fun i => flowProbe r D (.inl i) z)
          (fun i => z ∈ secondNeighbors (flowProbe r D) (.inl i)) :=
      h Unit (flowProbe r D) (flowProbe_oriented hr D) (fun _ _ => Iff.rfl)
        (fun _ _ hi => hD hi) z
    constructor
    · intro k
      apply flowCovered_weaken (test ∅ (Finset.empty_subset B) (.inl k))
      · exact fun _ hi => hi
      · intro i hi
        obtain ⟨hne, hn, w, hiw, hwk⟩ := (template_mem_secondNeighbors _ _ _).1 hi
        cases w with
        | inl j =>
          exact (template_mem_secondNeighbors r i k).2
            ⟨fun e => hne (congrArg (Sum.inl : V → V ⊕ Unit) e), hn, j, hiw, hwk⟩
        | inr t => exact False.elim hwk
    · intro D hD
      apply flowCovered_weaken (test D hD (.inr ()))
      · exact fun _ hi => hi
      · intro i hi
        obtain ⟨_, hn, w, hiw, hwt⟩ := (template_mem_secondNeighbors _ _ _).1 hi
        cases w with
        | inl j => exact ⟨hn, j, hwt, hiw⟩
        | inr t => exact False.elim hwt
```
