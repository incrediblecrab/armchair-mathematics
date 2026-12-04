```lean
section TwoOption
variable {I : Type} [Fintype I] [DecidableEq I]

-- Reindex an axis by a reference matching. Keeping color i selects i;
-- switching it selects h i. Surjectivity is exact coverage since the two
-- finite sides have equal size.
theorem two_axis {h : I → I} {s : Finset I} :
    Function.Surjective (fun i => if i ∈ s then h i else i) ↔ s.image h = s := by
  classical
  constructor
  · intro hs
    have sub : s ⊆ s.image h := by
      intro i hi
      obtain ⟨j, hj⟩ := hs i
      by_cases hj' : j ∈ s
      · exact Finset.mem_image.mpr ⟨j, hj', by simpa [hj'] using hj⟩
      · have : j = i := by simpa [hj'] using hj
        exact (hj' (this.symm ▸ hi)).elim
    exact (Finset.eq_of_subset_of_card_le sub Finset.card_image_le).symm
  · intro hs i
    by_cases hi : i ∈ s
    · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (hs.symm ▸ hi)
      exact ⟨j, by simpa [hj] using he⟩
    · exact ⟨i, by simp [hi]⟩

def twoGood (r c : I → I) (s : Finset I) : Prop :=
  s.image r = s ∧ s.image c = s

noncomputable def twoActive (r c : I → I) : Finset I := by
  classical
  exact Finset.univ.filter fun i => ∃ s, twoGood r c s ∧ i ∈ s

theorem two_mem_active {r c : I → I} {i : I} :
    i ∈ twoActive r c ↔ ∃ s, twoGood r c s ∧ i ∈ s := by
  classical
  simp [twoActive]

def twoKey (r c : I → I) (i : I) : Set (Finset I) :=
  {s | twoGood r c s ∧ i ∈ s}

noncomputable def twoBuild (r c : I → I) (t : Finset (Set (Finset I))) : Finset I := by
  classical
  exact (twoActive r c).filter fun i => twoKey r c i ∈ t

theorem two_active_image {r c h : I → I}
    (axis : ∀ s, twoGood r c s → s.image h = s) :
    (twoActive r c).image h = twoActive r c := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨s, hs, hj⟩ := two_mem_active.mp hj
    exact two_mem_active.mpr ⟨s, hs, axis s hs ▸ Finset.mem_image_of_mem h hj⟩
  · intro hi
    obtain ⟨s, hs, hi⟩ := two_mem_active.mp hi
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp ((axis s hs).symm ▸ hi)
    exact Finset.mem_image.mpr ⟨j, two_mem_active.mpr ⟨s, hs, hj⟩, he⟩

theorem two_build_axis {r c h : I → I}
    (axis : ∀ s, twoGood r c s → s.image h = s) (t : Finset (Set (Finset I))) :
    (twoBuild r c t).image h = twoBuild r c t := by
  classical
  have inv := two_active_image axis
  have inj : Set.InjOn h (↑(twoActive r c) : Set I) :=
    Finset.card_image_iff.mp (congrArg Finset.card inv)
  have key {i : I} (hi : i ∈ twoActive r c) : twoKey r c i = twoKey r c (h i) := by
    ext s
    change (twoGood r c s ∧ i ∈ s) ↔ (twoGood r c s ∧ h i ∈ s)
    constructor
    · rintro ⟨hs, his⟩
      exact ⟨hs, axis s hs ▸ Finset.mem_image_of_mem h his⟩
    · rintro ⟨hs, hh⟩
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp ((axis s hs).symm ▸ hh)
      have eji : j = i := inj (two_mem_active.mpr ⟨s, hs, hj⟩) hi he
      exact ⟨hs, eji ▸ hj⟩
  have sub : (twoBuild r c t).image h ⊆ twoBuild r c t := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hia, hit⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr
      ⟨inv ▸ Finset.mem_image_of_mem h hia, key hia ▸ hit⟩
  apply Finset.eq_of_subset_of_card_le sub
  have inj' : Set.InjOn h (↑(twoBuild r c t) : Set I) :=
    inj.mono (fun _ hx => (Finset.mem_filter.mp hx).1)
  exact (Finset.card_image_of_injOn inj').ge

theorem two_build_good {r c : I → I} (t : Finset (Set (Finset I))) :
    twoGood r c (twoBuild r c t) :=
  ⟨two_build_axis (fun _ hs => hs.1) t, two_build_axis (fun _ hs => hs.2) t⟩

theorem two_build_image {r c : I → I} {s : Finset I} (hs : twoGood r c s) :
    twoBuild r c (s.image (twoKey r c)) = s := by
  classical
  ext i
  simp only [twoBuild, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨_, j, hj, he⟩
    have h : s ∈ twoKey r c j := ⟨hs, hj⟩
    rw [he] at h
    exact h.2
  · intro hi
    exact ⟨two_mem_active.mpr ⟨s, hs, hi⟩, i, hi, rfl⟩

theorem two_image_build {r c : I → I} {t : Finset (Set (Finset I))}
    (ht : t ⊆ (twoActive r c).image (twoKey r c)) :
    (twoBuild r c t).image (twoKey r c) = t := by
  classical
  ext k
  constructor
  · intro hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact (Finset.mem_filter.mp hi).2
  · intro hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (ht hk)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hk⟩, rfl⟩

end TwoOption
```
