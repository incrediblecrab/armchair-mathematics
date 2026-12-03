```lean
namespace BlockProbability

open _root_.Problem.Problem

open scoped Classical in
theorem code {W : Type} [Fintype W] (R : W → W → Prop) (a b : W) :
    signedNeighbor R a b =
      (if b ∈ secondNeighbors R a then -1 else if R a b then 1 else 0) := by
  classical
  by_cases hs : b ∈ secondNeighbors R a
  · have hn : ¬ R a b := (Finset.mem_filter.mp (show b ∈ Finset.univ.filter
        (fun w => w ≠ a ∧ ¬ R a w ∧ ∃ c, R a c ∧ R c w) from hs)).2.2.1
    simp [signedNeighbor, hs, firstNeighbors, hn]
  · simp [signedNeighbor, hs, firstNeighbors]

theorem tight {W : Type} [Fintype W] (R : W → W → Prop)
    (z : W → ℚ) (hz : ∀ a, 0 ≤ z a) (hnorm : ∑ a, z a = 1) (b : W) :
    (∑ a, z a * (signedNeighbor R a b : ℚ)) ≤ -1 ↔
      ∀ a, 0 < z a → b ∈ secondNeighbors R a := by
  classical
  let t (a : W) := z a * ((signedNeighbor R a b : ℚ) + 1)
  have he : ∑ a, t a = (∑ a, z a * (signedNeighbor R a b : ℚ)) + 1 := by
    simp only [t, mul_add, mul_one, Finset.sum_add_distrib, hnorm]
  have ht (a : W) : 0 ≤ t a := by
    apply mul_nonneg (hz a)
    rw [code]
    split_ifs <;> norm_num
  constructor
  · intro h a ha
    by_contra hb
    have hp : 0 < t a := by
      apply mul_pos ha
      rw [code, if_neg hb]
      split_ifs <;> norm_num
    have hsum : 0 < ∑ c, t c :=
      Finset.sum_pos' (fun c _ => ht c) ⟨a, Finset.mem_univ _, hp⟩
    linarith
  · intro h
    have hzero : ∑ a, t a = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : 0 < z a
      · simp [t, code, h a ha]
      · simp [t, le_antisymm (le_of_not_gt ha) (hz a)]
    linarith

theorem normalized_iff {I W : Type} [Fintype I] [Fintype W]
    (Q : I → I → Prop) (R : W → W → Prop) (p : W → I) (hQ : IsOriented Q)
    (hmap : ∀ a b, p a ≠ p b → R a b → Q (p a) (p b))
    (i : I) (z : W → ℚ) (hz : ∀ a, 0 ≤ z a) (hnorm : ∑ a, z a = 1)
    (hoff : ∀ a, p a ≠ i → z a = 0) :
    (∀ b, (∑ a, z a * (signedNeighbor R a b : ℚ)) ≤
      (signedNeighbor Q i (p b) : ℚ)) ↔
    (∀ b, p b = i → (∑ a, z a * (signedNeighbor R a b : ℚ)) ≤ 0) ∧
    (∀ b, p b ∈ secondNeighbors Q i → ∀ a, 0 < z a → b ∈ secondNeighbors R a) := by
  classical
  have diag : signedNeighbor Q i i = 0 := by
    simp [signedNeighbor, firstNeighbors, secondNeighbors, hQ.loopless]
  constructor
  · intro hr
    constructor
    · intro b hb
      simpa only [hb, diag, Int.cast_zero] using hr b
    · intro b hb
      apply (tight R z hz hnorm b).mp
      simpa only [code Q, if_pos hb, Int.cast_neg, Int.cast_one] using hr b
  · rintro ⟨hin, hsec⟩ b
    by_cases hbi : p b = i
    · simpa only [hbi, diag, Int.cast_zero] using hin b hbi
    by_cases hs : p b ∈ secondNeighbors Q i
    · simpa only [code Q, if_pos hs, Int.cast_neg, Int.cast_one] using
        (tight R z hz hnorm b).mpr (hsec b hs)
    rw [code Q, if_neg hs]
    split_ifs with hfirst
    · simp only [Int.cast_one]
      calc
        _ ≤ ∑ a, z a * 1 := by
          apply Finset.sum_le_sum
          intro a _
          apply mul_le_mul_of_nonneg_left _ (hz a)
          rw [code R]
          split_ifs <;> norm_num
        _ = 1 := by simpa using hnorm
    · simp only [Int.cast_zero]
      apply Finset.sum_nonpos
      intro a _
      by_cases hai : p a = i
      · have hn : ¬ R a b := fun hab => hfirst (hai ▸ hmap a b
            (fun he => hbi (he.symm.trans hai)) hab)
        apply mul_nonpos_of_nonneg_of_nonpos (hz a)
        rw [code R]
        split_ifs <;> simp_all
      · simp [hoff a hai]

end BlockProbability
```
