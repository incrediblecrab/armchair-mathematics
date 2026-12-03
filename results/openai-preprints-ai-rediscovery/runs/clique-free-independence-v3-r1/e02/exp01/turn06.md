```lean
theorem thinning_inclusion_moment {V : Type*} [DecidableEq V]
    (S B : Finset V) (hBS : B ⊆ S) (q : ℝ) :
    (∑ T ∈ S.powerset, if B ⊆ T then
      q ^ T.card * (1-q) ^ (S \ T).card else 0) = q ^ B.card := by
  classical
  let g : V → ℝ := fun u => if u ∈ B then 0 else 1-q
  have hout (u : V) (hu : u ∈ S \ B) : q + g u = 1 := by
    simp [g, (Finset.mem_sdiff.mp hu).2]
  have hin (u : V) (hu : u ∈ B) : q + g u = q := by simp [g, hu]
  calc
    _ = ∑ T ∈ S.powerset, (∏ _u ∈ T, q) * ∏ u ∈ S \ T, g u := by
      apply Finset.sum_congr rfl
      intro T _
      by_cases h : B ⊆ T
      · have hg : (∏ u ∈ S \ T, g u) = ∏ _u ∈ S \ T, (1-q) := by
          apply Finset.prod_congr rfl
          intro u hu
          exact if_neg (fun hub => (Finset.mem_sdiff.mp hu).2 (h hub))
        simp [h, hg]
      · obtain ⟨x, hxB, hxT⟩ := Finset.not_subset.mp h
        have hx := Finset.mem_sdiff.mpr ⟨hBS hxB, hxT⟩
        have hg : (∏ u ∈ S \ T, g u) = 0 :=
          Finset.prod_eq_zero hx (if_pos hxB)
        simp [h, hg]
    _ = ∏ u ∈ S, (q + g u) := by rw [Finset.prod_add]
    _ = (∏ u ∈ S \ B, (q + g u)) * ∏ u ∈ B, (q + g u) :=
      (Finset.prod_sdiff hBS).symm
    _ = (∏ _u ∈ S \ B, (1 : ℝ)) * ∏ _u ∈ B, q := by
      rw [Finset.prod_congr rfl hout, Finset.prod_congr rfl hin]
    _ = _ := by simp

-- Use singleton blockers to count T, B_v to count surviving vertices,
-- and B_u ∪ B_v on ordered edges to count twice the surviving edges.
theorem thinning_weighted_count {V J : Type*} [DecidableEq V]
    (S : Finset V) (I : Finset J) (B : J → Finset V) (f : J → ℝ)
    (hB : ∀ j ∈ I, B j ⊆ S) (q : ℝ) :
    (∑ T ∈ S.powerset, (q ^ T.card * (1-q) ^ (S \ T).card) *
      ∑ j ∈ I, (if B j ⊆ T then f j else 0)) =
      ∑ j ∈ I, f j * q ^ (B j).card := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← thinning_inclusion_moment S (B j) (hB j hj) q, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : B j ⊆ T <;> simp [h, mul_comm]
```
