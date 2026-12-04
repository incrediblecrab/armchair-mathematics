```lean
namespace LoadConsequence

abbrev FalseProduct : Prop :=
  ∀ {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (z : I → Bool) (B : K → Finset I) (w : K → ℝ)
    (u v : ℕ), f z = false → (∀ k, 0 ≤ w k) →
    (∀ k, 0 < w k → f (flip z (B k)) = true) →
    (∀ i, (∑ k, if i ∈ B k then w k else 0) ≤ 1) →
    (∀ y, f y = false → sensitivityAt f y ≤ u) →
    (∀ y, f y = true → sensitivityAt f y ≤ v) →
    v ≤ 3 → (∑ k, w k) ≤ (u : ℝ) * (v : ℝ)

theorem both_colors (prod : FalseProduct) {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (z : I → Bool) (B : K → Finset I) (w : K → ℝ)
    (u v : ℕ) (hw : ∀ k, 0 ≤ w k)
    (hit : ∀ k, 0 < w k → f (flip z (B k)) ≠ f z)
    (cap : ∀ i, (∑ k, if i ∈ B k then w k else 0) ≤ 1)
    (same : ∀ y, f y = f z → sensitivityAt f y ≤ u)
    (opp : ∀ y, f y ≠ f z → sensitivityAt f y ≤ v)
    (hv : v ≤ 3) : (∑ k, w k) ≤ (u : ℝ) * (v : ℝ) := by
  classical
  let g (y : I → Bool) := decide (f y ≠ f z)
  have compare (a b c : Bool) :
      (decide (a ≠ c) ≠ decide (b ≠ c)) ↔ a ≠ b := by
    cases a <;> cases b <;> cases c <;> decide
  have hs (y : I → Bool) : sensitivityAt g y = sensitivityAt f y := by
    simp only [sensitivityAt, g, compare]
  apply prod g z B w u v (by simp [g]) hw
    (fun k hk => by simpa [g] using hit k hk) cap _ _ hv
  · intro y hy
    exact (hs y).symm ▸ same y (by simpa [g] using hy)
  · intro y hy
    exact (hs y).symm ▸ opp y (by simpa [g] using hy)

private theorem unit_load {I : Type} (blocks : Finset (Finset I))
    (sep : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) (i : I) :
    (∑ A : ↥blocks, if i ∈ A.val then (1 : ℝ) else 0) ≤ 1 := by
  classical
  by_cases ex : ∃ A : ↥blocks, i ∈ A.val
  · obtain ⟨A,hA⟩ := ex
    calc
      _ ≤ ∑ B : ↥blocks, if B = A then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro B _
        by_cases e : B = A
        · subst B; simp [hA]
        · have hB : i ∉ B.val := fun hb =>
            Finset.disjoint_left.mp
              (sep B.val B.property A.val A.property (fun eq => e (Subtype.ext eq))) hb hA
          simp [e,hB]
      _ = 1 := by simp
  · have nh (A : ↥blocks) : i ∉ A.val := fun h => ex ⟨A,h⟩
    simp [nh]

theorem block_at (prod : FalseProduct) {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (z : I → Bool) (u v : ℕ)
    (same : ∀ y, f y = f z → sensitivityAt f y ≤ u)
    (opp : ∀ y, f y ≠ f z → sensitivityAt f y ≤ v)
    (hv : v ≤ 3) : blockSensitivityAt f z ≤ u * v := by
  classical
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro blocks _
  split_ifs with h
  · have r := both_colors prod f z (fun A : ↥blocks => A.val) (fun _ => (1 : ℝ))
      u v (fun _ => zero_le_one) (fun A _ => (h.2 A.val A.property).2)
      (unit_load blocks h.1) same opp hv
    have card : (blocks.card : ℝ) ≤ (u : ℝ) * (v : ℝ) := by simpa using r
    exact_mod_cast card
  · exact Nat.zero_le _

theorem local_square (prod : FalseProduct) {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (z : I → Bool)
    (opp : ∀ y, f y ≠ f z → sensitivityAt f y ≤ 3) :
    blockSensitivityAt f z ≤ sensitivity f ^ 2 := by
  have cap (y : I → Bool) : sensitivityAt f y ≤ sensitivity f :=
    Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y)
  calc
    _ ≤ sensitivity f * min 3 (sensitivity f) :=
      block_at prod f z _ _ (fun y _ => cap y)
        (fun y hy => le_min (opp y hy) (cap y)) (min_le_left _ _)
    _ ≤ sensitivity f * sensitivity f := Nat.mul_le_mul_left _ (min_le_right _ _)
    _ = _ := (pow_two _).symm

theorem high_opposite_reduction (prod : FalseProduct) :
    P ↔ ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (z : Fin n → Bool),
      (∃ y, f y ≠ f z ∧ 4 ≤ sensitivityAt f y) →
        (blockSensitivityAt f z : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2 := by
  classical
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C, fun n f z _ => le_trans ?_ (h n f)⟩
    exact_mod_cast (show blockSensitivityAt f z ≤ blockSensitivity f from
      Finset.le_sup (f := blockSensitivityAt f) (Finset.mem_univ z))
  · rintro ⟨C,h⟩
    refine ⟨max C 1, fun n f => ?_⟩
    let R : ℝ := max C 1 * (sensitivity f : ℝ) ^ 2
    have hR : 0 ≤ R :=
      mul_nonneg (zero_le_one.trans (le_max_right C 1)) (sq_nonneg _)
    have point (z : Fin n → Bool) : (blockSensitivityAt f z : ℝ) ≤ R := by
      by_cases big : ∃ y, f y ≠ f z ∧ 4 ≤ sensitivityAt f y
      · exact (h n f z big).trans
          (mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg _))
      · have opp (y : Fin n → Bool) (hy : f y ≠ f z) : sensitivityAt f y ≤ 3 := by
          by_contra! bad
          exact big ⟨y, hy, by omega⟩
        have cast : (blockSensitivityAt f z : ℝ) ≤ (sensitivity f : ℝ) ^ 2 := by
          exact_mod_cast local_square prod f z opp
        exact cast.trans (by simpa only [R, one_mul] using
          mul_le_mul_of_nonneg_right (le_max_right C 1) (sq_nonneg (sensitivity f : ℝ)))
    have discrete : blockSensitivity f ≤ ⌊R⌋₊ := by
      apply Finset.sup_le
      intro z _
      exact Nat.le_floor (point z)
    exact (Nat.cast_le.mpr discrete).trans (Nat.floor_le hR)

end LoadConsequence
```
