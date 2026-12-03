```lean
namespace LayerCapacity

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def demand (r : V → V → Prop) [DecidableRel r] (d : ℕ)
    (H J : V → Finset V) (i b : V) : ℕ :=
  (d + 1 + (H i).card + (J i).card) -
    (2 * (firstNeighbors r i).card + ((H i).filter (fun t => ¬ r t b)).card)

def load (A : Finset V) (J : V → Finset V) (w : V → V → ℕ) (b c : V) : ℕ :=
  ∑ i ∈ A, if c ∈ J i then w i b else 0

/-- A necessary condition for every vertex in `A` to be bad. It eliminates
all internal arc variables of `B` from the budget: for the pair `{b,c}`,
at most the larger of the two directional loads can be supplied. The
weights may depend on both the parent and the second-layer vertex. -/
theorem projected_budget (r : V → V → Prop) [DecidableRel r] (hr : IsOriented r)
    (A B : Finset V) (d : ℕ) (H J : V → Finset V) (w : V → V → ℕ)
    (hd : ∀ b ∈ B, d ≤ (firstNeighbors r b).card)
    (hbad : ∀ i ∈ A, (secondNeighbors r i).card < (firstNeighbors r i).card)
    (hdis : ∀ i ∈ A, Disjoint (H i) (J i))
    (hJ : ∀ i ∈ A, J i ⊆ B)
    (hreach : ∀ i ∈ A, H i ∪ J i ⊆ firstNeighbors r i ∪ secondNeighbors r i)
    (hw : ∀ i ∈ A, ∀ b ∈ B, ¬ r i b → w i b = 0) :
    2 * (∑ b ∈ B, ∑ i ∈ A, w i b * demand r d H J i b) ≤
      ∑ b ∈ B, ∑ c ∈ B,
        if b = c then 0 else max (load A J w b c) (load A J w c b) := by
  have covers {i b : V} (hib : r i b) :
      firstNeighbors r b ⊆ firstNeighbors r i ∪ secondNeighbors r i := by
    intro c hc
    have hbc : r b c := by simpa [firstNeighbors] using hc
    by_cases hic : r i c
    · exact Finset.mem_union_left _ (by simpa [firstNeighbors] using hic)
    · apply Finset.mem_union_right
      have hne : c ≠ i := by rintro rfl; exact hr.asymmetric hib hbc
      have hp : ∃ t, r i t ∧ r t c := ⟨b, hib, hbc⟩
      simp [secondNeighbors, hne, hic, hp]

  have local_bound (i : V) (hi : i ∈ A) (b : V) (hb : b ∈ B) (hib : r i b) :
      demand r d H J i b ≤ (J i ∩ firstNeighbors r b).card := by
    have hsub : (H i ∪ J i) ∪ firstNeighbors r b ⊆
        firstNeighbors r i ∪ secondNeighbors r i := by
      intro c hc
      rcases Finset.mem_union.mp hc with h | h
      · exact hreach i hi h
      · exact covers hib h
    have miss : (H i ∩ firstNeighbors r b).card ≤
        ((H i).filter (fun t => ¬ r t b)).card := by
      apply Finset.card_le_card
      intro t ht
      obtain ⟨hm, he⟩ := Finset.mem_inter.mp ht
      have hbt : r b t := by simpa [firstNeighbors] using he
      exact Finset.mem_filter.mpr ⟨hm, hr.asymmetric hbt⟩
    have split_inter : (H i ∪ J i) ∩ firstNeighbors r b =
        (H i ∩ firstNeighbors r b) ∪ (J i ∩ firstNeighbors r b) := by
      ext t
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
    have count := Finset.card_union_add_card_inter (H i ∪ J i) (firstNeighbors r b)
    rw [split_inter, Finset.card_union_of_disjoint (hdis i hi)] at count
    have bound₁ := Finset.card_le_card hsub
    have bound₂ := Finset.card_union_le (firstNeighbors r i) (secondNeighbors r i)
    have bound₃ := Finset.card_union_le (H i ∩ firstNeighbors r b) (J i ∩ firstNeighbors r b)
    have deg := hd b hb
    have bad := hbad i hi
    unfold demand
    omega

  let used (b c : V) := if r b c then load A J w b c else 0
  have row_bound (b : V) (hb : b ∈ B) :
      (∑ i ∈ A, w i b * demand r d H J i b) ≤ ∑ c ∈ B, used b c := by
    calc
      _ ≤ ∑ i ∈ A, ∑ c ∈ B, if r b c then (if c ∈ J i then w i b else 0) else 0 := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hib : r i b
        · have hf : B.filter (fun c => r b c ∧ c ∈ J i) = J i ∩ firstNeighbors r b := by
            ext c
            simp only [Finset.mem_filter, Finset.mem_inter, firstNeighbors,
              Finset.mem_univ, true_and]
            exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hJ i hi h.1, h.2, h.1⟩⟩
          calc
            _ ≤ w i b * (J i ∩ firstNeighbors r b).card :=
              Nat.mul_le_mul_left _ (local_bound i hi b hb hib)
            _ = ∑ c ∈ B, if r b c ∧ c ∈ J i then w i b else 0 := by
              rw [← Finset.sum_filter, hf]
              simp [nsmul_eq_mul, Nat.mul_comm]
            _ = _ := by
              apply Finset.sum_congr rfl
              intro c _
              by_cases h : r b c <;> simp [h]
        · simp [hw i hi b hb hib]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        by_cases h : r b c <;> simp [used, load, h]

  have pair_bound (b c : V) : used b c + used c b ≤
      if b = c then 0 else max (load A J w b c) (load A J w c b) := by
    by_cases he : b = c
    · subst c
      simp [used, hr.loopless]
    by_cases hbc : r b c
    · simpa [used, he, hbc, hr.asymmetric hbc] using
        (le_max_left (load A J w b c) (load A J w c b))
    · by_cases hcb : r c b
      · simpa [used, he, hbc, hcb] using
          (le_max_right (load A J w b c) (load A J w c b))
      · simp [used, he, hbc, hcb]

  have swap : (∑ b ∈ B, ∑ c ∈ B, used c b) = ∑ b ∈ B, ∑ c ∈ B, used b c :=
    Finset.sum_comm
  calc
    _ ≤ 2 * (∑ b ∈ B, ∑ c ∈ B, used b c) :=
      Nat.mul_le_mul_left 2 (Finset.sum_le_sum row_bound)
    _ = ∑ b ∈ B, ∑ c ∈ B, (used b c + used c b) := by
      simp only [two_mul, Finset.sum_add_distrib, swap]
    _ ≤ _ := Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => pair_bound b c

end LayerCapacity
```
