```lean
open scoped BigOperators

/-- Thin to bounded degree while destroying only a designated family of triples.
In the blocker approach, the triples can be just the triangles having two
low-overlap neighbors at one vertex; there is no charge for other triangles. -/
theorem thin_away_exceptional_triangles {V : Type*} [Fintype V] [DecidableEq V]
    (E T : Finset (Finset V)) (s D : ℕ) (hs : s ≤ Fintype.card V)
    (hE : ∀ e ∈ E, e.card = 2) (hT : ∀ t ∈ T, t.card = 3) :
    ∃ U : Finset V, U.card ≤ s ∧ (∀ t ∈ T, ¬ t ⊆ U) ∧
      (∀ v ∈ U, (E.filter (fun e => v ∈ e ∧ e ⊆ U)).card ≤ D) ∧
      (Fintype.card V).choose s * ((D + 1) * s) ≤
        (Fintype.card V).choose s * ((D + 1) * U.card) +
        E.card * (Fintype.card V - 2).choose (s - 2) +
        (D + 1) * (T.card * (Fintype.card V - 3).choose (s - 3)) := by
  classical
  let sample := (Finset.univ : Finset V).powersetCard s
  let inside (F : Finset (Finset V)) (A : Finset V) := F.filter (fun e => e ⊆ A)
  let hit (F : Finset (Finset V)) (A : Finset V) (v : V) :=
    F.filter (fun e => v ∈ e ∧ e ⊆ A)
  let cost (A : Finset V) := (inside E A).card + (D + 1) * (inside T A).card
  have supersets (b : Finset V) (r : ℕ) (hb : b.card = r) :
      (sample.filter (fun A => b ⊆ A)).card ≤
        (Fintype.card V - r).choose (s - r) := by
    let C := ((Finset.univ : Finset V) \ b).powersetCard (s - r)
    have hsub : sample.filter (fun A => b ⊆ A) ⊆ C.image (fun z => b ∪ z) := by
      intro A hA
      obtain ⟨ha, hba⟩ := Finset.mem_filter.mp hA
      have hac : A.card = s := (Finset.mem_powersetCard.mp ha).2
      refine Finset.mem_image.mpr ⟨A \ b, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
      · rw [Finset.card_sdiff_of_subset hba, hac, hb]
      · ext x
        by_cases hx : x ∈ b
        · simp [hx, hba hx]
        · simp [hx]
    calc
      _ ≤ (C.image (fun z => b ∪ z)).card := Finset.card_le_card hsub
      _ ≤ C.card := Finset.card_image_le
      _ = _ := by
        dsimp only [C]
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ b),
          Finset.card_univ, hb]
  have incidences (F : Finset (Finset V)) (r : ℕ) (hr : ∀ b ∈ F, b.card = r) :
      ∑ A ∈ sample, (inside F A).card ≤ F.card * (Fintype.card V - r).choose (s - r) := by
    calc
      _ = ∑ A ∈ sample, ∑ b ∈ F, (if b ⊆ A then 1 else 0 : ℕ) := by
        simp [inside, Finset.sum_boole]
      _ = ∑ b ∈ F, ∑ A ∈ sample, (if b ⊆ A then 1 else 0 : ℕ) := Finset.sum_comm
      _ ≤ ∑ _b ∈ F, (Fintype.card V - r).choose (s - r) := by
        apply Finset.sum_le_sum
        intro b hb
        simpa [Finset.sum_boole] using supersets b r (hr b hb)
      _ = _ := by simp [nsmul_eq_mul]
  have splitCost (F : Finset (Finset V)) (A : Finset V) (v : V) :
      (inside F (A.erase v)).card + (hit F A v).card = (inside F A).card := by
    have hd : Disjoint (inside F (A.erase v)) (hit F A v) := by
      apply Finset.disjoint_left.mpr
      intro e he he'
      have h := (Finset.mem_filter.mp he).2 ((Finset.mem_filter.mp he').2.1)
      exact (Finset.mem_erase.mp h).1 rfl
    rw [← Finset.card_union_of_disjoint hd]
    congr 1
    ext e
    simp only [inside, hit, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨he, ha⟩ | ⟨he, _, ha⟩)
      · exact ⟨he, fun z hz => (Finset.mem_erase.mp (ha hz)).2⟩
      · exact ⟨he, ha⟩
    · rintro ⟨he, ha⟩
      by_cases hv : v ∈ e
      · exact Or.inr ⟨he, hv, ha⟩
      · exact Or.inl ⟨he, fun z hz =>
          Finset.mem_erase.mpr ⟨fun heq => hv (heq ▸ hz), ha hz⟩⟩
  have prune (A : Finset V) : ∃ U ⊆ A, (∀ t ∈ T, ¬ t ⊆ U) ∧
      (∀ v ∈ U, (hit E U v).card ≤ D) ∧
      (D + 1) * A.card ≤ (D + 1) * U.card + cost A := by
    induction A using Finset.strongInductionOn
    rename_i A ih
    by_cases good : (∀ t ∈ T, ¬ t ⊆ A) ∧ (∀ v ∈ A, (hit E A v).card ≤ D)
    · exact ⟨A, Finset.Subset.rfl, good.1, good.2, by omega⟩
    have step : ∃ v ∈ A, D + 1 ≤ (hit E A v).card + (D + 1) * (hit T A v).card := by
      by_cases ht : ∀ t ∈ T, ¬ t ⊆ A
      · have hn : ¬ (∀ v ∈ A, (hit E A v).card ≤ D) := fun h => good ⟨ht, h⟩
        push_neg at hn
        obtain ⟨v, hv, hdeg⟩ := hn
        exact ⟨v, hv, by omega⟩
      · push_neg at ht
        obtain ⟨t, ht, hta⟩ := ht
        have hp : 0 < t.card := by rw [hT t ht]; decide
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hp
        have h1 : 1 ≤ (hit T A v).card :=
          Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hv, hta⟩⟩
        have hpay := Nat.mul_le_mul_left (D + 1) h1
        rw [Nat.mul_one] at hpay
        exact ⟨v, hta hv, by omega⟩
    obtain ⟨v, hv, hpay⟩ := step
    have hcost : cost (A.erase v) + (D + 1) ≤ cost A := by
      calc
        _ ≤ cost (A.erase v) + ((hit E A v).card + (D + 1) * (hit T A v).card) :=
          Nat.add_le_add_left hpay _
        _ = cost A := by
          dsimp only [cost]
          rw [← splitCost E A v, ← splitCost T A v, Nat.mul_add]
          omega
    obtain ⟨U, hu, ht, hdeg, hbound⟩ := ih (A.erase v) (Finset.erase_ssubset hv)
    refine ⟨U, fun z hz => (Finset.mem_erase.mp (hu hz)).2, ht, hdeg, ?_⟩
    have hc := Finset.card_erase_add_one hv
    calc
      (D + 1) * A.card = (D + 1) * (A.erase v).card + (D + 1) := by
        rw [← hc, Nat.mul_add, Nat.mul_one]
      _ ≤ ((D + 1) * U.card + cost (A.erase v)) + (D + 1) := Nat.add_le_add_right hbound _
      _ ≤ _ := by omega
  have hc : sample.card = (Fintype.card V).choose s := by simp [sample]
  have hne : sample.Nonempty := Finset.card_pos.mp (by rw [hc]; exact Nat.choose_pos hs)
  obtain ⟨A, ha, hmin⟩ := sample.exists_min_image cost hne
  have hac : A.card = s := (Finset.mem_powersetCard.mp ha).2
  have hcost : sample.card * cost A ≤ E.card * (Fintype.card V - 2).choose (s - 2) +
      (D + 1) * (T.card * (Fintype.card V - 3).choose (s - 3)) := by
    calc
      _ = ∑ _B ∈ sample, cost A := by simp [nsmul_eq_mul]
      _ ≤ ∑ B ∈ sample, cost B := Finset.sum_le_sum fun B hB => hmin B hB
      _ = (∑ B ∈ sample, (inside E B).card) + (D + 1) * ∑ B ∈ sample, (inside T B).card := by
        simp only [cost, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := Nat.add_le_add (incidences E 2 hE) (Nat.mul_le_mul_left _ (incidences T 3 hT))
  obtain ⟨U, hU, ht, hdeg, hp⟩ := prune A
  refine ⟨U, hac ▸ Finset.card_le_card hU, ht, hdeg, ?_⟩
  have h := Nat.mul_le_mul_left sample.card hp
  rw [Nat.mul_add, hc, hac] at h
  rw [hc] at hcost
  omega
```
