```lean
namespace SingletonNormalization

theorem saturate {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (S : Finset I) (hs : ∀ i ∈ S, f (flip x {i}) ≠ f x)
    (w : Finset I → ℝ) (nn : ∀ B, 0 ≤ w B)
    (hit : ∀ B, 0 < w B → f (flip x B) ≠ f x)
    (load : ∀ i : I, (∑ B : Finset I, if i ∈ B then w B else 0) ≤ 1) :
    ∃ v : Finset I → ℝ,
      (∀ B, 0 ≤ v B) ∧
      (∀ B, 0 < v B → f (flip x B) ≠ f x) ∧
      (∀ i : I, (∑ B : Finset I, if i ∈ B then v B else 0) ≤ 1) ∧
      (∀ i ∈ S, v {i} = 1) ∧
      (∀ B, 0 < v B → Disjoint B S ∨ ∃ i ∈ S, B = {i}) ∧
      (∑ B, w B) ≤ ∑ B, v B := by
  classical
  let r (B : Finset I) := if Disjoint B S then w B else 0
  let p (B : Finset I) := ∑ j ∈ S, if B = {j} then (1 : ℝ) else 0
  have rn (B : Finset I) : 0 ≤ r B := by
    by_cases h : Disjoint B S <;> simp [r, h, nn B]
  have pn (B : Finset I) : 0 ≤ p B := by
    apply Finset.sum_nonneg
    intro j _
    split <;> norm_num
  have kind (B : Finset I) (h : 0 < r B + p B) :
      (0 < w B ∧ Disjoint B S) ∨ ∃ i ∈ S, B = {i} := by
    by_cases hb : ∃ i ∈ S, B = {i}
    · exact Or.inr hb
    · have hp : p B = 0 :=
        Finset.sum_eq_zero fun j hj => if_neg (fun e => hb ⟨j, hj, e⟩)
      by_cases hd : Disjoint B S
      · exact Or.inl ⟨by simpa [r, hd, hp] using h, hd⟩
      · simp [r, hd, hp] at h
  have pmass : (∑ B, p B) = (S.card : ℝ) := by
    dsimp only [p]
    rw [Finset.sum_comm]
    simp
  have pload (i : I) :
      (∑ B : Finset I, if i ∈ B then p B else 0) = if i ∈ S then (1 : ℝ) else 0 := by
    calc
      _ = ∑ B : Finset I, ∑ j ∈ S,
            if B = {j} then (if i = j then (1 : ℝ) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro B _
        by_cases hi : i ∈ B
        · rw [if_pos hi]
          apply Finset.sum_congr rfl
          intro j _
          by_cases he : B = {j}
          · subst B
            simp only [Finset.mem_singleton] at hi
            simp [hi]
          · simp [he]
        · rw [if_neg hi]
          symm
          apply Finset.sum_eq_zero
          intro j _
          by_cases he : B = {j}
          · subst B
            simp only [Finset.mem_singleton] at hi
            simp [hi]
          · simp [he]
      _ = _ := by rw [Finset.sum_comm]; simp
  refine ⟨fun B => r B + p B, fun B => add_nonneg (rn B) (pn B), ?_, ?_, ?_, ?_, ?_⟩
  · intro B hb
    rcases kind B hb with ⟨hw, _⟩ | ⟨i, hi, rfl⟩
    · exact hit B hw
    · exact hs i hi
  · intro i
    have splitLoad :
        (∑ B : Finset I, if i ∈ B then r B + p B else 0) =
        (∑ B : Finset I, if i ∈ B then r B else 0) +
        (∑ B : Finset I, if i ∈ B then p B else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro B _
      by_cases h : i ∈ B <;> simp [h]
    rw [splitLoad, pload]
    by_cases hi : i ∈ S
    · have hr : (∑ B : Finset I, if i ∈ B then r B else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro B _
        by_cases hB : i ∈ B
        · have hd : ¬ Disjoint B S := fun h => Finset.disjoint_left.mp h hB hi
          simp [hB, r, hd]
        · simp [hB]
      simp [hi, hr]
    · simp only [if_neg hi, add_zero]
      apply le_trans _ (load i)
      apply Finset.sum_le_sum
      intro B _
      by_cases hb : i ∈ B <;> by_cases hd : Disjoint B S <;> simp [r, hb, hd, nn B]
  · intro i hi
    have hd : ¬ Disjoint ({i} : Finset I) S :=
      fun h => Finset.disjoint_left.mp h (Finset.mem_singleton_self _) hi
    have hf : (S.filter fun j => i = j) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => h.2.symm
      · rintro rfl
        exact ⟨hi, rfl⟩
    simp [r, p, hd, hi, hf]
  · intro B hb
    exact (kind B hb).imp And.right id
  · have localBound (B : Finset I) :
        w B ≤ r B + ∑ j ∈ S, if j ∈ B then w B else 0 := by
      have non (j : I) (_ : j ∈ S) : 0 ≤ (if j ∈ B then w B else 0) := by
        split <;> simp [nn B]
      by_cases hd : Disjoint B S
      · simpa only [r, if_pos hd] using
          (le_add_of_nonneg_right (Finset.sum_nonneg non) :
            w B ≤ w B + ∑ j ∈ S, if j ∈ B then w B else 0)
      · obtain ⟨i, hiB, hiS⟩ := Finset.not_disjoint_iff.mp hd
        simpa [r, hd, hiB] using Finset.single_le_sum non hiS
    have sumload :
        (∑ B : Finset I, ∑ i ∈ S, if i ∈ B then w B else 0) ≤ (S.card : ℝ) := by
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => load i
        _ = _ := by simp
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Finset I)))
      (fun B _ => localBound B)
    rw [Finset.sum_add_distrib] at h ⊢
    rw [pmass]
    exact h.trans (add_le_add (le_refl _) sumload)

end SingletonNormalization

namespace PairIncidence

theorem twice_unordered {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (T : Finset I) (neutral : ∀ i ∈ T, f (flip x {i}) = f x)
    (r : I → ℕ) (inj : Function.Injective r) :
    (∑ i ∈ T, ∑ j ∈ T,
      if f (flip (flip x {i}) {j}) ≠ f (flip x {i}) then (1 : ℕ) else 0) =
      2 * ∑ i ∈ T, (T.filter fun j => r i < r j ∧ f (flip x {i,j}) ≠ f x).card := by
  classical
  let c (i j : I) : ℕ := if r i < r j ∧ f (flip x {i,j}) ≠ f x then 1 else 0
  have decomp (i : I) (hi : i ∈ T) (j : I) :
      (if f (flip (flip x {i}) {j}) ≠ f (flip x {i}) then (1 : ℕ) else 0) =
        c i j + c j i := by
    by_cases h : i = j
    · subst j
      have inv : flip (flip x {i}) {i} = x := by
        funext k
        by_cases e : k = i <;> simp [flip, e]
      simp [inv, neutral i hi, c]
    · have move : flip (flip x {i}) {j} = flip x {i,j} := by
        funext k
        by_cases ei : k = i
        · subst k; simp [flip, h]
        · by_cases ej : k = j
          · subst k; simp [flip, ei]
          · simp [flip, ei, ej]
      rcases lt_or_gt_of_ne (show r i ≠ r j from fun e => h (inj e)) with lt | gt
      · simp [c, move, neutral i hi, lt, not_lt.mpr lt.le]
      · simp [c, move, neutral i hi, gt, not_lt.mpr gt.le, Finset.pair_comm j i]
  have one (i : I) : (∑ j ∈ T, c i j) =
      (T.filter fun j => r i < r j ∧ f (flip x {i,j}) ≠ f x).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  calc
    _ = ∑ i ∈ T, ∑ j ∈ T, (c i j + c j i) :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => decomp i hi j
    _ = (∑ i ∈ T, ∑ j ∈ T, c i j) + (∑ i ∈ T, ∑ j ∈ T, c j i) := by
      simp only [Finset.sum_add_distrib]
    _ = _ := by
      have sw : (∑ i ∈ T, ∑ j ∈ T, c j i) = ∑ i ∈ T, ∑ j ∈ T, c i j := Finset.sum_comm
      rw [sw, ← two_mul]
      simp_rw [one]

end PairIncidence
```
