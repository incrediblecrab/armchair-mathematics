```lean
namespace SplitRestore

/-- More than `q` of the original rows have sensitive subblocks of width
at most `w`, all at the same input of the original base color. -/
def Short {I J : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (W : J → Finset I) (w q : ℕ) : Prop :=
  ∃ (y : I → Bool) (S : Finset J) (V : J → Finset I),
    f y = f x ∧ q < S.card ∧
      ∀ i ∈ S, V i ⊆ W i ∧ (V i).card ≤ w ∧ f (flip y (V i)) ≠ f y

private theorem join_flip {I : Type} (x : I → Bool) (S T : Finset I) :
    flip (flip x S) (T \ S) = flip x (S ∪ T) := by
  classical
  funext j
  by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp [flip, hs, ht]

private theorem top {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (u : ℕ)
    (hu : ∀ y, f y = f x → sensitivityAt f y ≤ u) (U : Finset I) :
    ∃ A : Finset I, A ⊆ U ∧ f (flip x A) = f x ∧ (U \ A).card ≤ u := by
  classical
  let D := U.powerset.filter fun A => f (flip x A) = f x
  have hzero : flip x (∅ : Finset I) = x := by funext j; simp [flip]
  have hD : (∅ : Finset I) ∈ D := by simp [D, hzero]
  obtain ⟨A, ha, hmax⟩ := Finset.exists_max_image D (fun A => A.card) ⟨_, hD⟩
  obtain ⟨hsub, hred⟩ := Finset.mem_filter.mp ha
  have hAU := Finset.mem_powerset.mp hsub
  refine ⟨A, hAU, hred, le_trans ?_ (hu _ hred)⟩
  unfold sensitivityAt
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hjU, hjA⟩ := Finset.mem_sdiff.mp hj
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  have move : flip (flip x A) {j} = flip x (insert j A) := by
    funext v
    by_cases hv : v = j
    · subst v; simp [flip, hjA]
    · simp [flip, hv]
  rw [move]
  intro same
  have hnew : insert j A ∈ D := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hjU, hAU⟩),
      same.trans hred⟩
  have h := hmax (insert j A) hnew
  simp [hjA] at h

/-- For *any prescribed* split of the rows into disjoint columns, either
many rows shorten at one common input, or all but a bounded number of row
endpoints are restored in *every* column. The anchor in each column is
shared across all the restored rows.

For two halves of width `b`, taking `e = 0` gives width `b` in the
first alternative and at most `2 * (q + u)` exceptions in the second.
Allowing `e` extra bits divides the hole charge by `e + 1`. -/
theorem shorten_or_restore_columns {I J C : Type}
    [Fintype I] [Fintype J] [Fintype C]
    (f : (I → Bool) → Bool) (x : I → Bool)
    (W : J → Finset I) (H : C → J → Finset I)
    (hd : Pairwise fun i j => Disjoint (W i) (W j))
    (hit : ∀ i, f (flip x (W i)) ≠ f x)
    (part : ∀ c i, H c i ⊆ W i)
    (cols : Pairwise fun c d =>
      Disjoint (Finset.univ.biUnion (H c)) (Finset.univ.biUnion (H d)))
    (u b e q : ℕ)
    (hu : ∀ y, f y = f x → sensitivityAt f y ≤ u)
    (width : ∀ c i, (W i \ H c i).card ≤ b) :
    Short f x W (b + e) q ∨
    ∃ (D : Finset J) (A : C → Finset I),
      D.card ≤ Fintype.card C * (q + u / (e + 1)) ∧
      (∀ c, A c ⊆ Finset.univ.biUnion (H c) ∧ f (flip x (A c)) = f x ∧
        ((Finset.univ.biUnion (H c)) \ A c).card ≤ u) ∧
      (∀ i, Pairwise fun c d => Disjoint (A c \ W i) (A d \ W i)) ∧
      ∀ i, i ∉ D → ∀ c, (A c \ W i).Nonempty ∧
        f (flip (flip x (W i)) (A c \ W i)) = f x := by
  classical
  by_cases short : Short f x W (b + e) q
  · exact Or.inl short
  right
  let U (c : C) : Finset I := Finset.univ.biUnion (H c)
  choose A sub red holes using fun c : C => top f x u hu (U c)
  let miss (c : C) (i : J) := H c i \ A c
  let bad (c : C) := Finset.univ.filter fun i : J => e < (miss c i).card
  let fail (c : C) := Finset.univ.filter fun i : J =>
    f (flip x (A c ∪ W i)) ≠ f x
  have loss (c : C) : (bad c).card * (e + 1) ≤ u := calc
    _ = ∑ _i ∈ bad c, (e + 1) := by simp
    _ ≤ ∑ i ∈ bad c, (miss c i).card := by
      apply Finset.sum_le_sum
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    _ = ((bad c).biUnion (miss c)).card := by
      symm
      apply Finset.card_biUnion
      intro i _ j _ ne
      exact (hd ne).mono
        (fun z hz => part c i (Finset.mem_sdiff.mp hz).1)
        (fun z hz => part c j (Finset.mem_sdiff.mp hz).1)
    _ ≤ (U c \ A c).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨i, _, hm⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hm
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hin⟩, hout⟩
    _ ≤ u := holes c
  have narrow (c : C) (i : J) (hi : i ∉ bad c) :
      (W i \ A c).card ≤ b + e := by
    have hm : (miss c i).card ≤ e := by simpa [bad] using hi
    have inc : W i \ A c ⊆ (W i \ H c i) ∪ miss c i := by
      intro z hz
      obtain ⟨hw, ha⟩ := Finset.mem_sdiff.mp hz
      by_cases hh : z ∈ H c i
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hh, ha⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hh⟩)
    exact (Finset.card_le_card inc).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (width c i) hm))
  have few (c : C) : (fail c \ bad c).card ≤ q := by
    by_contra! big
    apply short
    refine ⟨flip x (A c), fail c \ bad c, fun i => W i \ A c, red c, big, ?_⟩
    intro i hi
    obtain ⟨hf, hb⟩ := Finset.mem_sdiff.mp hi
    refine ⟨fun z hz => (Finset.mem_sdiff.mp hz).1, narrow c i hb, ?_⟩
    rw [join_flip, red c]
    exact (Finset.mem_filter.mp hf).2
  have cap (c : C) : (fail c).card ≤ q + u / (e + 1) := by
    have inc : fail c ⊆ (fail c \ bad c) ∪ bad c := by
      intro i hi
      by_cases hb : i ∈ bad c
      · exact Finset.mem_union_right _ hb
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hb⟩)
    have hb : (bad c).card ≤ u / (e + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < e + 1)).mpr (loss c)
    exact (Finset.card_le_card inc).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (few c) hb))
  let D := Finset.univ.biUnion fail
  refine ⟨D, A, ?_, fun c => ⟨sub c, red c, holes c⟩, ?_, ?_⟩
  · calc
      D.card ≤ ∑ c, (fail c).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _c : C, (q + u / (e + 1)) := Finset.sum_le_sum fun c _ => cap c
      _ = _ := by simp
  · intro i c d ne
    exact (cols ne).mono
      (fun z hz => sub c (Finset.mem_sdiff.mp hz).1)
      (fun z hz => sub d (Finset.mem_sdiff.mp hz).1)
  · intro i hi c
    have same : f (flip x (A c ∪ W i)) = f x := by
      by_contra hn
      exact hi (Finset.mem_biUnion.mpr
        ⟨c, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩)
    have restore : f (flip (flip x (W i)) (A c \ W i)) = f x := by
      rw [join_flip, Finset.union_comm]
      exact same
    refine ⟨Finset.nonempty_iff_ne_empty.mpr ?_, restore⟩
    intro he
    exact hit i (by simpa [he, flip] using restore)

end SplitRestore
```
