```lean
namespace QuarticSlicePack

-- Count the load on a set of coordinates, not just on a single coordinate.
theorem set_load {I : Type} [DecidableEq I] (F : Finset (Finset I))
    (w : Finset I → ℝ)
    (load : ∀ i, (∑ B ∈ F, if i ∈ B then w B else 0) ≤ 1)
    (T : Finset I) :
    (∑ B ∈ F, w B * ((B ∩ T).card : ℝ)) ≤ T.card := by
  classical
  calc
    _ = ∑ B ∈ F, ∑ i ∈ T, if i ∈ B then w B else 0 := by
      apply Finset.sum_congr rfl
      intro B _
      rw [← Finset.sum_filter]
      have h : T.filter (fun i => i ∈ B) = B ∩ T := by
        ext i
        simp [and_comm]
      rw [h]
      simp [mul_comm]
    _ = ∑ i ∈ T, ∑ B ∈ F, if i ∈ B then w B else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ T, (1 : ℝ) := Finset.sum_le_sum fun i _ => load i
    _ = _ := by simp

-- E is fixed to its base value. A controls f on this slice.
-- Blocks leaving the slice cost one unit of exceptional-coordinate
-- load; blocks staying in it can be priced using only A and singletons.
theorem slice_price {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → Bool) (x : I → Bool)
    (E A : Finset I)
    (controls : ∀ B : Finset I, Disjoint B E →
      f (flip x B) = f (flip x (B ∩ A)))
    (F : Finset (Finset I)) (w : Finset I → ℝ)
    (hit : ∀ B ∈ F, f (flip x B) ≠ f x)
    (pos : ∀ B ∈ F, 0 ≤ w B)
    (load : ∀ i, (∑ B ∈ F, if i ∈ B then w B else 0) ≤ 1) :
    2 * (∑ B ∈ F, w B) ≤
      2 * (E.card : ℝ) + A.card + sensitivityAt f x := by
  classical
  let S := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have empty_flip : flip x ∅ = x := by
    funext k
    simp [flip]
  have charge (B : Finset I) (hB : B ∈ F) :
      2 ≤ 2 * (B ∩ E).card + (B ∩ A).card + (B ∩ S).card := by
    by_cases he : Disjoint B E
    · have hne : (B ∩ A).Nonempty := by
        by_contra hn
        have h0 := Finset.not_nonempty_iff_eq_empty.mp hn
        exact hit B hB (by rw [controls B he, h0, empty_flip])
      by_cases h2 : 2 ≤ (B ∩ A).card
      · omega
      · have hone : (B ∩ A).card = 1 := by
          have := Finset.card_pos.mpr hne
          omega
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hone
        have hib : i ∈ B := (Finset.mem_inter.mp
          (show i ∈ B ∩ A by rw [hi]; simp)).1
        have his : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h := hit B hB
          rwa [controls B he, hi] at h⟩
        have hs := Finset.card_pos.mpr
          (show (B ∩ S).Nonempty from ⟨i, Finset.mem_inter.mpr ⟨hib, his⟩⟩)
        omega
    · have hn : (B ∩ E).Nonempty := by
        rw [Finset.not_disjoint_iff_nonempty_inter] at he
        exact he
      have := Finset.card_pos.mpr hn
      omega
  have weighted (B : Finset I) (hB : B ∈ F) :
      2 * w B ≤ 2 * (w B * ((B ∩ E).card : ℝ)) +
        w B * ((B ∩ A).card : ℝ) + w B * ((B ∩ S).card : ℝ) := by
    have hc : (2 : ℝ) ≤ 2 * ((B ∩ E).card : ℝ) +
        ((B ∩ A).card : ℝ) + ((B ∩ S).card : ℝ) := by
      exact_mod_cast charge B hB
    nlinarith only [mul_le_mul_of_nonneg_left hc (pos B hB)]
  have total := Finset.sum_le_sum weighted
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  have hE := set_load F w load E
  have hA := set_load F w load A
  have hS := set_load F w load S
  change 2 * (∑ B ∈ F, w B) ≤ 2 * (E.card : ℝ) + A.card + S.card
  linarith

-- Small n uses all coordinates. For large n the exceptional bits cost
-- at most six, while a degree-three slice has at most 16 active bits.
theorem excludes_weight_gt_sixteen (n e : ℕ) (q : ℝ)
    (gap : e + 2 * n ≤ 64)
    (ambient : 2*q ≤ (n : ℝ) + 4)
    (slice : 2*q ≤ 2*(e : ℝ) + 16 + 4) : q ≤ 16 := by
  by_cases hn : n ≤ 28
  · have h : (n : ℝ) ≤ 28 := by exact_mod_cast hn
    linarith
  · have he : e ≤ 6 := by omega
    have h : (e : ℝ) ≤ 6 := by exact_mod_cast he
    linarith

end QuarticSlicePack
```
