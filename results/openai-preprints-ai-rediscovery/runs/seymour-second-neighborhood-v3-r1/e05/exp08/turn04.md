```lean
namespace BlockDense

open _root_.Problem.Problem

def inside {I W : Type} (p : W → I) (R : W → W → Prop) (a b : W) : Prop :=
  p a = p b ∧ R a b

theorem internal_le {I W : Type} [Fintype W] (p : W → I) (R : W → W → Prop)
    {a b : W} (hab : p a = p b) :
    signedNeighbor R a b ≤ signedNeighbor (inside p R) a b := by
  classical
  have hf : b ∈ firstNeighbors (inside p R) a ↔ b ∈ firstNeighbors R a := by
    simp [firstNeighbors, inside, hab]
  have hs : b ∈ secondNeighbors (inside p R) a → b ∈ secondNeighbors R a := by
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨hne, hn, c, hac, hcb⟩
    exact ⟨hne, fun h => hn ⟨hab, h⟩, c, hac.2, hcb.2⟩
  simp only [signedNeighbor, hf]
  split_ifs <;> grind

theorem external_le {I W : Type} [Fintype I] [Fintype W]
    (Q : I → I → Prop) (R : W → W → Prop) (p : W → I)
    (hmap : ∀ a b, p a ≠ p b → R a b → Q (p a) (p b))
    (hpath : ∀ a b, p b ∈ secondNeighbors Q (p a) → ∃ c, R a c ∧ R c b)
    {a b : W} (hab : p a ≠ p b) :
    signedNeighbor R a b ≤ signedNeighbor Q (p a) (p b) := by
  classical
  have hf : b ∈ firstNeighbors R a → p b ∈ firstNeighbors Q (p a) := by
    simpa [firstNeighbors] using hmap a b hab
  have hs : p b ∈ secondNeighbors Q (p a) → b ∈ secondNeighbors R a := by
    intro h
    obtain ⟨c, hac, hcb⟩ := hpath a b h
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    exact ⟨fun e => hab (congrArg p e.symm), fun he => h.2.1 (hmap a b hab he),
      c, hac, hcb⟩
  unfold signedNeighbor
  split_ifs <;> grind

theorem row_of_routes {I W : Type} [Fintype I] [Fintype W]
    (Q : I → I → Prop) (R : W → W → Prop) (p : W → I) (hQ : IsOriented Q)
    (hmap : ∀ a b, p a ≠ p b → R a b → Q (p a) (p b))
    (hpath : ∀ a b, p b ∈ secondNeighbors Q (p a) → ∃ c, R a c ∧ R c b)
    (z : I → W → ℚ) (hz : ∀ i a, 0 ≤ z i a)
    (hoff : ∀ i a, p a ≠ i → z i a = 0) (hnorm : ∀ i, ∑ a, z i a = 1)
    (hint : ∀ b, (∑ a, z (p b) a * (signedNeighbor (inside p R) a b : ℚ)) ≤ 0) :
    ∀ i b, (∑ a, z i a * (signedNeighbor R a b : ℚ)) ≤
      (signedNeighbor Q i (p b) : ℚ) := by
  classical
  intro i b
  by_cases hi : i = p b
  · subst i
    have hdiag : signedNeighbor Q (p b) (p b) = 0 := by
      simp [signedNeighbor, firstNeighbors, secondNeighbors, hQ.loopless]
    calc
      _ ≤ ∑ a, z (p b) a * (signedNeighbor (inside p R) a b : ℚ) := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : p a = p b
        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast internal_le p R ha) (hz _ _)
        · simp [hoff _ _ ha]
      _ ≤ _ := by simpa [hdiag] using hint b
  · calc
      _ ≤ ∑ a, z i a * (signedNeighbor Q i (p b) : ℚ) := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : p a = i
        · have hh := external_le Q R p hmap hpath (a := a) (b := b)
              (fun e => hi (ha.symm.trans e))
          rw [ha] at hh
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (hz _ _)
        · simp [hoff _ _ ha]
      _ = _ := by rw [← Finset.sum_mul, hnorm, one_mul]

end BlockDense
```
