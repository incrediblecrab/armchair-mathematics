```lean
noncomputable def clippedCellDepth {X : Type*} [PseudoMetricSpace X]
    (t : ℝ) (C : Set X) (x : X) : ℝ :=
  sInf (insert t ((fun z : X => dist x z) '' Cᶜ))

theorem le_clippedCellDepth_iff {X : Type*} [PseudoMetricSpace X]
    (t : ℝ) (C : Set X) (x : X) (a : ℝ) :
    a ≤ clippedCellDepth t C x ↔ a ≤ t ∧ ∀ z, z ∉ C → a ≤ dist x z := by
  let A : Set ℝ := insert t ((fun z : X => dist x z) '' Cᶜ)
  have hb : BddBelow A := by
    refine ⟨min t 0, ?_⟩
    rintro u (rfl | ⟨z, _, rfl⟩)
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans dist_nonneg
  change a ≤ sInf A ↔ _
  constructor
  · intro h
    exact ⟨h.trans (csInf_le hb (Or.inl rfl)), fun z hz =>
      h.trans (csInf_le hb (Or.inr ⟨z, hz, rfl⟩))⟩
  · rintro ⟨ht, hd⟩
    apply le_csInf (show A.Nonempty from ⟨t, Or.inl rfl⟩)
    rintro u (rfl | ⟨z, hz, rfl⟩)
    · exact ht
    · exact hd z hz

theorem clippedCellDepth_lip {X : Type*} [PseudoMetricSpace X]
    (t : ℝ) (C : Set X) (x y : X) :
    |clippedCellDepth t C x - clippedCellDepth t C y| ≤ dist x y := by
  have one (p q : X) : clippedCellDepth t C p - dist p q ≤ clippedCellDepth t C q := by
    obtain ⟨ht, hd⟩ := (le_clippedCellDepth_iff t C p _).mp le_rfl
    apply (le_clippedCellDepth_iff ..).mpr
    constructor
    · linarith [show 0 ≤ dist p q from dist_nonneg]
    · intro z hz
      linarith [hd z hz, dist_triangle p q z]
  have h := one y x
  rw [dist_comm y x] at h
  exact abs_le.mpr ⟨by linarith, by linarith [one x y]⟩

theorem partition_padded_radii (M : ℕ) (u : Fin M → ℝ) (s t : ℝ) (ht : 0 < t) :
    ∃ good : Finset (Fin (2*M)), M ≤ good.card ∧
      ∀ j ∈ good, ∀ i, t ≤ |u i - (s + 4*(j.val : ℝ)*t)| := by
  classical
  let bad (i : Fin M) := Finset.univ.filter
    (fun j : Fin (2*M) => |u i - (s + 4*(j.val : ℝ)*t)| < t)
  have single (i : Fin M) : (bad i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro j hj k hk
    have H (a b : Fin (2*M)) (ha : a ∈ bad i) (hb : b ∈ bad i)
        (hab : a.val < b.val) : False := by
      have hgap : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
        exact_mod_cast (show a.val + 1 ≤ b.val from hab)
      have h1 : |u i - (s + 4*(a.val : ℝ)*t)| < t := (Finset.mem_filter.mp ha).2
      have h2 : |u i - (s + 4*(b.val : ℝ)*t)| < t := (Finset.mem_filter.mp hb).2
      nlinarith only [(abs_lt.mp h1).2, (abs_lt.mp h2).1,
        mul_le_mul_of_nonneg_right hgap ht.le, ht]
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact H _ _ hj hk h
    · exact H _ _ hk hj h
  let B := Finset.univ.biUnion bad
  have hB : B.card ≤ M := calc
    B.card ≤ ∑ i : Fin M, (bad i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin M, 1 := Finset.sum_le_sum (fun i _ => single i)
    _ = M := by simp
  refine ⟨Finset.univ \ B, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · intro j hj i
    by_contra! h
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
```
