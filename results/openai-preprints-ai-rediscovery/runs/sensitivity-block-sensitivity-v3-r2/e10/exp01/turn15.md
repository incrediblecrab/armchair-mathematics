```lean
namespace SyndromePacking

noncomputable def active {I : Type} [Fintype I] (f : (I → Bool) → Bool) : Finset I :=
  Finset.univ.filter fun i => ∃ y, f (flip y {i}) ≠ f y

theorem flip_disjoint_union {I : Type} (x : I → Bool) (A B : Finset I)
    (h : Disjoint A B) : flip x (A ∪ B) = flip (flip x A) B := by
  classical
  funext i
  by_cases ha : i ∈ A
  · have hb : i ∉ B := fun hi => Finset.disjoint_left.mp h ha hi
    simp [flip, ha, hb]
  · by_cases hb : i ∈ B <;> simp [flip, ha, hb]

theorem inactive_flip {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (B : Finset I) (h : ∀ i ∈ B, i ∉ active f) :
    f (flip x B) = f x := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have he : flip x ∅ = x := by funext i; simp [flip]
    rw [he]
  | @insert i B hi ih =>
    have hs : f (flip (flip x B) {i}) = f (flip x B) := by
      by_contra hn
      exact h i (Finset.mem_insert_self _ _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, flip x B, hn⟩)
    have hd : Disjoint B {i} := by simpa using hi
    have hu : insert i B = B ∪ {i} := by ext j; simp [or_comm]
    rw [hu, flip_disjoint_union x B {i} hd, hs]
    exact ih fun j hj => h j (Finset.mem_insert_of_mem hj)

theorem flip_active_inter {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (B : Finset I) : f (flip x B) = f (flip x (B ∩ active f)) := by
  classical
  let T := active f
  have he : B ∩ T ∪ (B \ T) = B := by
    ext j
    by_cases hj : j ∈ T <;> simp [hj]
  have hd : Disjoint (B ∩ T) (B \ T) :=
    Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp h).2
  calc
    _ = f (flip x (B ∩ T ∪ (B \ T))) := by rw [he]
    _ = _ := by
      rw [flip_disjoint_union _ _ _ hd]
      exact inactive_flip f _ _ fun _ h => (Finset.mem_sdiff.mp h).2

theorem disjoint_inter_budget {I : Type} [DecidableEq I]
    (J : Finset (Finset I)) (T : Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B) :
    (∑ B ∈ J, (B ∩ T).card) ≤ T.card := by
  classical
  have he : (J.biUnion fun B => B ∩ T).card = ∑ B ∈ J, (B ∩ T).card := by
    apply Finset.card_biUnion
    intro A hA B hB hne
    exact Finset.disjoint_left.mpr fun _ h h' =>
      Finset.disjoint_left.mp (hd A hA B hB hne) (Finset.mem_inter.mp h).1 (Finset.mem_inter.mp h').1
  rw [← he]
  exact Finset.card_le_card fun i hi => by
    obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_inter.mp hB).2

theorem packing_active_budget {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (J : Finset (Finset I))
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hs : ∀ B ∈ J, f (flip x B) ≠ f x) :
    2 * J.card ≤ (active f).card + sensitivityAt f x := by
  classical
  let T := active f
  let D := Finset.univ.filter fun i => f (flip x {i}) ≠ f x
  have hb (B : Finset I) (hm : B ∈ J) : 2 ≤ (B ∩ T).card + (B ∩ D).card := by
    have hne := hs B hm
    rw [flip_active_inter] at hne
    change f (flip x (B ∩ T)) ≠ f x at hne
    by_cases hn : (B ∩ T).Nonempty
    · obtain ⟨i, hi⟩ := hn
      by_cases hc : (B ∩ T).card ≤ 1
      · have he : B ∩ T = {i} := by
          ext j
          constructor
          · intro hj
            exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hc j hj i hi)
          · intro hj
            simpa only [Finset.mem_singleton.mp hj] using hi
        rw [he] at hne
        have hD : i ∈ B ∩ D := Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hi).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        have hpos := Finset.card_pos.mpr (show (B ∩ D).Nonempty from ⟨i, hD⟩)
        rw [he, Finset.card_singleton]
        omega
      · omega
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      have he₀ : flip x ∅ = x := by funext i; simp [flip]
      exact False.elim (hne (by rw [he, he₀]))
  change 2*J.card ≤ T.card + D.card
  calc
    _ = ∑ _B ∈ J, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ B ∈ J, ((B ∩ T).card + (B ∩ D).card) := Finset.sum_le_sum hb
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact Nat.add_le_add (disjoint_inter_budget J T hd) (disjoint_inter_budget J D hd)

theorem twice_blockSensitivity_le {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    2 * blockSensitivity f ≤ (active f).card + sensitivity f := by
  classical
  obtain ⟨x, _, hx⟩ := (Finset.univ : Finset (I → Bool)).exists_max_image
    (blockSensitivityAt f) Finset.univ_nonempty
  have hx' : blockSensitivity f ≤ blockSensitivityAt f x := Finset.sup_le hx
  let score := fun J : Finset (Finset I) =>
    if (∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ J, B.Nonempty ∧ f (flip x B) ≠ f x) then J.card else 0
  obtain ⟨J, _, hJ⟩ := Finset.univ.exists_max_image score Finset.univ_nonempty
  have hJ' : blockSensitivityAt f x ≤ score J := Finset.sup_le hJ
  have hloc : sensitivityAt f x ≤ sensitivity f :=
    Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)
  dsimp only [score] at hJ'
  split at hJ'
  · rename_i h
    have := packing_active_budget f x J h.1 (fun B hm => (h.2 B hm).2)
    omega
  · omega

end SyndromePacking
```
