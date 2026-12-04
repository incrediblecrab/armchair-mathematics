```lean
namespace ProductFold

def toggle {q : ℕ} (A B : Finset (Fin q)) : Finset (Fin q) :=
  Finset.univ.filter (fun i => if i ∈ A then i ∉ B else i ∈ B)

theorem toggle_twice {q : ℕ} (A B : Finset (Fin q)) :
    toggle A (toggle A B) = B := by
  ext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [toggle, ha, hb]

theorem mixed_cover_count {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (q h n : ℕ) (p : Finset (Fin q) → S) (o : S) (r : ℝ) (hr : 0 < r)
    (hball : ∀ A, dist (p A) o < (2 : ℝ)^n * r)
    (hsep : ∀ A B, h < (toggle A B).card → 2*r ≤ dist (p A) (p B)) :
    2^q ≤ b^n * ∑ j ∈ Finset.range (h+1), q.choose j := by
  classical
  obtain ⟨C, hC, hcov⟩ := partition_doubling_cover S b hb o r hr n
  let cell (c : S) := Finset.univ.filter (fun A : Finset (Fin q) => dist (p A) c < r)
  let layer (j : ℕ) := (Finset.univ : Finset (Fin q)).powersetCard j
  have bound (c : S) : (cell c).card ≤ ∑ j ∈ Finset.range (h+1), q.choose j := by
    by_cases hem : (cell c).Nonempty
    · obtain ⟨A, hA⟩ := hem
      have inj : Function.Injective (toggle A) := fun X Y e => by
        simpa only [toggle_twice] using congrArg (toggle A) e
      have sub : (cell c).image (toggle A) ⊆ (Finset.range (h+1)).biUnion layer := by
        intro Z hZ
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hZ
        have hdist : dist (p A) (p B) < 2*r := by
          have ha : dist (p A) c < r := (Finset.mem_filter.mp hA).2
          have hb' : dist (p B) c < r := (Finset.mem_filter.mp hB).2
          have ht := dist_triangle (p A) c (p B)
          rw [dist_comm c (p B)] at ht
          linarith
        have hm : (toggle A B).card ≤ h := by
          by_contra! hn
          exact (not_le_of_gt hdist) (hsep A B hn)
        exact Finset.mem_biUnion.mpr ⟨(toggle A B).card, Finset.mem_range.mpr (by omega),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
      calc
        (cell c).card = ((cell c).image (toggle A)).card :=
          (Finset.card_image_of_injective _ inj).symm
        _ ≤ ((Finset.range (h+1)).biUnion layer).card := Finset.card_le_card sub
        _ ≤ ∑ j ∈ Finset.range (h+1), (layer j).card := Finset.card_biUnion_le
        _ = _ := by simp [layer, Finset.card_powersetCard]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hem]
  have sub : (Finset.univ : Finset (Finset (Fin q))) ⊆ C.biUnion cell := by
    intro A _
    obtain ⟨c, hc, hpc⟩ := hcov (p A) (hball A)
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩⟩
  calc
    2^q = (Finset.univ : Finset (Finset (Fin q))).card := by simp
    _ ≤ (C.biUnion cell).card := Finset.card_le_card sub
    _ ≤ ∑ c ∈ C, (cell c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ C, ∑ j ∈ Finset.range (h+1), q.choose j :=
      Finset.sum_le_sum (fun c _ => bound c)
    _ = C.card * ∑ j ∈ Finset.range (h+1), q.choose j := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hC

theorem binomial_quarter_weight (q h : ℕ) (hh : h ≤ q) :
    (∑ j ∈ Finset.range (h+1), q.choose j) * 3^(q-h) ≤ 4^q := by
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ Finset.range (h+1), 3^(q-j) * q.choose j := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ ∑ j ∈ Finset.range (q+1), 3^(q-j) * q.choose j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intros
      exact Nat.zero_le _
    _ = 4^q := by simpa using (add_pow (1 : ℕ) 3 q).symm

end ProductFold
```
