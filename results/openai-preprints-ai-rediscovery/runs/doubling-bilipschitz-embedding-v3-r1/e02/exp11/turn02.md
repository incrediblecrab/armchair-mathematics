```lean
theorem reuse_local_labels {X : Type*} [PseudoMetricSpace X]
    (s : X → ℝ) (v : X → X → ℝ)
    (vs : ∀ x y, v x y = v y x)
    (vu : ∀ x y z, v x z ≤ max (v x y) (v y z))
    (vl : ∀ x y, v x y ≤ dist x y)
    (du : ∀ x y, dist x y ≤ |s x - s y| + v x y)
    (r : ℝ) (hr : 0 < r) (B : ℕ)
    (pack : ∀ (x : X) (W : Finset X), (∀ y ∈ W, dist y x < 8*r) →
      (∀ y ∈ W, ∀ z ∈ W, y ≠ z → r ≤ dist y z) → W.card ≤ B)
    (F : Finset X) :
    ∃ f : X → ℕ, (∀ x ∈ F, f x < B) ∧
      ∀ x ∈ F, ∀ y ∈ F, |s x - s y| ≤ 2*r → v x y < 4*r →
        (f x = f y ↔ v x y < r) := by
  classical
  induction F using Finset.strongInductionOn
  rename_i F ih
  by_cases hF : F.Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image F s hF
    obtain ⟨f, hf, he⟩ := ih (F.erase i) (Finset.erase_ssubset hi)
    let A := (F.erase i).filter (fun j => s i - s j ≤ 2*r ∧ v i j < 4*r)
    have memA {j : X} (hj : j ∈ A) :
        j ∈ F.erase i ∧ s i - s j ≤ 2*r ∧ v i j < 4*r :=
      Finset.mem_filter.mp hj
    have equivA {j k : X} (hj : j ∈ A) (hk : k ∈ A) :
        f j = f k ↔ v j k < r := by
      obtain ⟨hj', hjh, hjv⟩ := memA hj
      obtain ⟨hk', hkh, hkv⟩ := memA hk
      apply he j hj' k hk'
      · have jle := hmax j (Finset.mem_of_mem_erase hj')
        have kle := hmax k (Finset.mem_of_mem_erase hk')
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · apply lt_of_le_of_lt (vu j i k)
        rw [vs j i]
        exact max_lt hjv hkv
    have chooseLabel : ∃ n : ℕ, n < B ∧
        ∀ j ∈ A, (n = f j ↔ v i j < r) := by
      by_cases same : ∃ t ∈ A, v i t < r
      · obtain ⟨t, ht, hvt⟩ := same
        refine ⟨f t, hf t (memA ht).1, fun j hj => (equivA ht hj).trans ?_⟩
        constructor
        · intro h
          exact lt_of_le_of_lt (vu i t j) (max_lt hvt h)
        · intro h
          apply lt_of_le_of_lt (vu t i j)
          rw [vs t i]
          exact max_lt hvt h
      · let Pals := A.image f
        have inv (c : ℕ) (hc : c ∈ Pals) : ∃ j ∈ A, f j = c :=
          Finset.mem_image.mp hc
        let g (c : ℕ) := if h : c ∈ Pals then (inv c h).choose else i
        have spec (c : ℕ) (hc : c ∈ Pals) : g c ∈ A ∧ f (g c) = c := by
          simpa [g, hc] using (inv c hc).choose_spec
        let W := Pals.image g
        have Wsub {j : X} (hj : j ∈ W) : j ∈ A := by
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
          exact (spec c hc).1
        have iW : i ∉ W := fun hiW => (Finset.mem_erase.mp (memA (Wsub hiW)).1).1 rfl
        have sizeW : W.card = Pals.card := by
          apply Finset.card_image_of_injOn
          intro c hc d hd h
          exact (spec c hc).2.symm.trans ((congrArg f h).trans (spec d hd).2)
        have apart {j : X} (hj : j ∈ W) : r ≤ dist i j := by
          have h : ¬v i j < r := fun hv => same ⟨j, Wsub hj, hv⟩
          exact (le_of_not_gt h).trans (vl i j)
        have diff {j k : X} (hj : j ∈ W) (hk : k ∈ W) (hne : j ≠ k) :
            r ≤ dist j k := by
          apply le_trans _ (vl j k)
          apply le_of_not_gt
          intro hv
          have eq := (equivA (Wsub hj) (Wsub hk)).2 hv
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
          have cd := (spec c hc).2.symm.trans (eq.trans (spec d hd).2)
          exact hne (congrArg g cd)
        have size := pack i (insert i W) (by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · simpa using (show 0 < 8*r by positivity)
          · obtain ⟨hj', hs, hv⟩ := memA (Wsub hj)
            have hm := hmax j (Finset.mem_of_mem_erase hj')
            have h := du j i
            rw [abs_of_nonpos (sub_nonpos.mpr hm), vs j i] at h
            linarith) (by
          intro j hj k hk hne
          rcases Finset.mem_insert.mp hj with rfl | hj
          · rcases Finset.mem_insert.mp hk with rfl | hk
            · exact (hne rfl).elim
            · exact apart hk
          · rcases Finset.mem_insert.mp hk with rfl | hk
            · rw [dist_comm]; exact apart hj
            · exact diff hj hk hne)
        rw [Finset.card_insert_of_notMem iW, sizeW] at size
        have free : ∃ n ∈ Finset.range B, n ∉ Pals := by
          by_contra hn
          have sub : Finset.range B ⊆ Pals := by
            intro n hnB
            by_contra hnp
            exact hn ⟨n, hnB, hnp⟩
          have h := Finset.card_le_card sub
          rw [Finset.card_range] at h
          omega
        obtain ⟨n, hn, hnp⟩ := free
        refine ⟨n, Finset.mem_range.mp hn, fun j hj => ⟨?_, ?_⟩⟩
        · intro eq
          exact (hnp (Finset.mem_image.mpr ⟨j, hj, eq.symm⟩)).elim
        · intro hv
          exact (same ⟨j, hj, hv⟩).elim
    obtain ⟨n, hn, hmatch⟩ := chooseLabel
    have active {j : X} (hj : j ∈ F) (hne : j ≠ i)
        (hh : |s i - s j| ≤ 2*r) (hv : v i j < 4*r) : j ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hj⟩,
        (le_abs_self _).trans hh, hv⟩
    refine ⟨fun j => if j = i then n else f j, ?_, ?_⟩
    · intro j hj
      by_cases h : j = i
      · simpa [h] using hn
      · simpa [h] using hf j (Finset.mem_erase.mpr ⟨h, hj⟩)
    · intro j hj k hk hh hv
      by_cases h : j = i
      · subst j
        by_cases h' : k = i
        · subst k
          have hv0 := vl i i
          simp only [dist_self] at hv0
          simp [show v i i < r by linarith]
        · simpa [h'] using hmatch k (active hk h' hh hv)
      · by_cases h' : k = i
        · subst k
          rw [abs_sub_comm] at hh
          rw [vs j i] at hv ⊢
          simpa [h, eq_comm] using hmatch j (active hj h hh hv)
        · simpa [h, h'] using he j (Finset.mem_erase.mpr ⟨h, hj⟩)
            k (Finset.mem_erase.mpr ⟨h', hk⟩) hh hv
  · have h : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    subst F
    exact ⟨fun _ => 0, by simp, by simp⟩
```
