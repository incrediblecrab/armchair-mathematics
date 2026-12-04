```lean
namespace CertificateRefit

/-- At one base-colored input in the face supported on `U`, every opposite
certificate either supplies a sensitive coordinate in its positive part, or
can be reached by setting just its positives outside `U` and clearing just
its guards that were set in the face. -/
theorem simultaneous_refit {I J : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool)
    (B D : J → Finset I)
    (hsep : ∀ j, Disjoint (D j) (B j))
    (hcert : ∀ j (Z : Finset I), B j ⊆ Z → Disjoint (D j) Z →
      f (flip x Z) ≠ f x)
    (U : Finset I) :
    ∃ Y : Finset I, Y ⊆ U ∧ f (flip x Y) = f x ∧ ∀ j,
      (∃ i ∈ B j, i ∈ U ∧ i ∉ Y ∧
        f (flip (flip x Y) {i}) ≠ f (flip x Y)) ∨
      f (flip (flip x Y) ((B j \ U) ∪ (D j ∩ Y))) ≠ f (flip x Y) := by
  classical
  let F := U.powerset.filter fun Z => f (flip x Z) = f x
  have hzero : flip x (∅ : Finset I) = x := by
    funext i
    simp [flip]
  have hF : F.Nonempty := ⟨∅, by simp [F, hzero]⟩
  obtain ⟨Y, hY, hmax⟩ := Finset.exists_max_image F Finset.card hF
  have hYU : Y ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1
  have hc : f (flip x Y) = f x := (Finset.mem_filter.mp hY).2
  have hadd (i : I) (hiU : i ∈ U) (hiY : i ∉ Y) :
      f (flip (flip x Y) {i}) ≠ f (flip x Y) := by
    intro he
    have hs : flip (flip x Y) {i} = flip x (insert i Y) := by
      funext a
      by_cases ha : a = i
      · subst a
        simp [flip, hiY]
      · simp [flip, ha]
    have hm : insert i Y ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hYU), by rw [← hs, he, hc]⟩
    have hh := hmax (insert i Y) hm
    simp [hiY] at hh
  refine ⟨Y, hYU, hc, ?_⟩
  intro j
  by_cases hm : ∃ i ∈ B j, i ∈ U ∧ i ∉ Y
  · obtain ⟨i, hi, hiU, hiY⟩ := hm
    exact Or.inl ⟨i, hi, hiU, hiY, hadd i hiU hiY⟩
  · right
    let Z := (Y \ D j) ∪ (B j \ U)
    have hBZ : B j ⊆ Z := by
      intro i hi
      by_cases hiU : i ∈ U
      · have hiY : i ∈ Y := by
          by_contra hn
          exact hm ⟨i, hi, hiU, hn⟩
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
          ⟨hiY, fun hd => Finset.disjoint_left.mp (hsep j) hd hi⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hiU⟩)
    have hDZ : Disjoint (D j) Z := by
      apply Finset.disjoint_left.mpr
      intro i hd hz
      rcases Finset.mem_union.mp hz with hl | hr
      · exact (Finset.mem_sdiff.mp hl).2 hd
      · exact Finset.disjoint_left.mp (hsep j) hd (Finset.mem_sdiff.mp hr).1
    have hs : flip (flip x Y) ((B j \ U) ∪ (D j ∩ Y)) = flip x Z := by
      funext i
      by_cases hy : i ∈ Y
      · have hu := hYU hy
        by_cases hd : i ∈ D j <;> simp [flip, Z, hy, hu, hd]
      · by_cases hb : i ∈ B j <;> by_cases hu : i ∈ U <;>
          simp [flip, Z, hy, hb, hu]
    rw [hs, hc]
    exact hcert j Z hBZ hDZ

/-- Cross-certificate conflicts need not be absent. Even if arbitrarily many
other certificates guard a coordinate of `B j`, they do not obstruct the
packing bound unless they guard *two distinct* coordinates of some `B j`. -/
theorem packing_of_at_most_one_guarded_coordinate {I J : Type}
    [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x : I → Bool)
    (B D : J → Finset I) (w : J → ℝ) (d : ℝ)
    (hw : ∀ j, 0 ≤ w j)
    (hcap : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ d)
    (hsep : ∀ j, Disjoint (D j) (B j))
    (hcert : ∀ j (Z : Finset I), B j ⊆ Z → Disjoint (D j) Z →
      f (flip x Z) ≠ f x)
    (hthin : ∀ j, (B j ∩ Finset.univ.biUnion D).card ≤ 1) :
    ∃ y : I → Bool, f y = f x ∧
      (∑ j, w j) ≤ d * (sensitivityAt f y : ℝ) := by
  classical
  let G := Finset.univ.biUnion D
  let U := Finset.univ \ G
  obtain ⟨Y, hYU, hc, hfit⟩ := simultaneous_refit f x B D hsep hcert U
  let y := flip x Y
  let T := Finset.univ.filter fun i => f (flip y {i}) ≠ f y
  have hit (j : J) : ∃ i ∈ B j, i ∈ T := by
    rcases hfit j with ⟨i, hi, _, _, hs⟩ | hs
    · exact ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
    · have hDY : D j ∩ Y = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hd, hy⟩ := Finset.mem_inter.mp hi
        exact (Finset.mem_sdiff.mp (hYU hy)).2
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hd⟩)
      let R := B j \ U
      have hR : R = B j ∩ G := by
        ext i
        simp [R, U]
      have hsmall : R.card ≤ 1 := by rw [hR]; exact hthin j
      have hdiff : f (flip y R) ≠ f y := by simpa [R, y, hDY] using hs
      have hne : R.Nonempty := by
        by_contra hn
        have he := Finset.not_nonempty_iff_eq_empty.mp hn
        have hz : flip y R = y := by funext i; simp [he, flip]
        exact hdiff (congrArg f hz)
      have hone : R.card = 1 := by
        have := Finset.card_pos.mpr hne
        omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hone
      have hiR : i ∈ R := by simp [hi]
      exact ⟨i, (Finset.mem_sdiff.mp hiR).1, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [hi] using hdiff⟩⟩
  choose a haB haT using hit
  refine ⟨y, hc, ?_⟩
  calc
    (∑ j, w j) = ∑ j, ∑ i ∈ T, if a j = i then w j else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      simp [haT j]
    _ = ∑ i ∈ T, ∑ j, if a j = i then w j else 0 := Finset.sum_comm
    _ ≤ ∑ _i ∈ T, d := by
      apply Finset.sum_le_sum
      intro i _
      refine le_trans (Finset.sum_le_sum (g := fun j => if i ∈ B j then w j else 0) ?_) (hcap i)
      intro j _
      by_cases he : a j = i
      · have hb : i ∈ B j := he ▸ haB j
        simp [he, hb]
      · by_cases hb : i ∈ B j <;> simp [he, hb, hw j]
    _ = d * (sensitivityAt f y : ℝ) := by simp [T, sensitivityAt, mul_comm]

end CertificateRefit
```
