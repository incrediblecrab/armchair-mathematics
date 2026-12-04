```lean
open Classical in
theorem ramsey_core_degree_window
    {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (t : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    let E := Finset.univ.filter (fun C : Finset V =>
      C.card = 2 ∧ G.IsClique (C : Set V))
    let score (R : Finset V) :=
      (R.card : ℝ) - w * ((E.filter (fun C => C ⊆ R)).card : ℝ)
    ∃ U ⊆ S, ∃ I ⊆ S,
      G.IsIndepSet (I : Set V) ∧
      (∀ i ∈ I, ∀ u ∈ U, i ≠ u ∧ ¬ G.Adj i u) ∧
      (∀ u ∈ U, t ≤ (U.filter (G.Adj u)).card ∧
        w * ((U.filter (G.Adj u)).card : ℝ) ≤ 1) ∧
      score S ≤ score U + (t : ℝ) * I.card := by
  classical
  let E := Finset.univ.filter (fun C : Finset V =>
    C.card = 2 ∧ G.IsClique (C : Set V))
  let edges (R : Finset V) := E.filter (fun C => C ⊆ R)
  let N (R : Finset V) (v : V) := R.filter (G.Adj v)
  let score (R : Finset V) := (R.card : ℝ) - w * ((edges R).card : ℝ)
  have emono {R T : Finset V} (h : R ⊆ T) : edges R ⊆ edges T := by
    intro C hc
    obtain ⟨he, hR⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨he, fun _ hx => h (hR hx)⟩
  have lost (R : Finset V) (v : V) (hv : v ∈ R) :
      (N R v).card + (edges (R.erase v)).card ≤ (edges R).card := by
    let f (x : V) : Finset V := {v, x}
    have hinj : Set.InjOn f (↑(N R v) : Set V) := by
      intro x hx y _ hxy
      have hm : x ∈ f y := hxy ▸ (by simp [f] : x ∈ f x)
      have hne : x ≠ v := (Finset.mem_filter.mp hx).2.ne.symm
      simpa [f, hne] using hm
    have hsub : (N R v).image f ⊆ edges R \ edges (R.erase v) := by
      intro C hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hxR, hadj⟩ := Finset.mem_filter.mp hx
      have hpair : f x ⊆ R := by
        intro a ha
        change a ∈ ({v, x} : Finset V) at ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hv
        · exact hxR
      have hcl : G.IsClique (↑(f x) : Set V) := by
        intro a ha b hb hne
        change a ∈ ({v, x} : Finset V) at ha
        change b ∈ ({v, x} : Finset V) at hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hne rfl).elim
        · exact hadj
        · exact hadj.symm
        · exact (hne rfl).elim
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨?_, hpair⟩, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simp [f, hadj.ne], hcl⟩
      · intro he
        have hs : f x ⊆ R.erase v := (Finset.mem_filter.mp he).2
        exact (Finset.mem_erase.mp (hs (by simp [f] : v ∈ f x))).1 rfl
    have hes : edges (R.erase v) ⊆ edges R :=
      emono (fun _ hx => (Finset.mem_erase.mp hx).2)
    have hcard : ((N R v).image f).card = (N R v).card := by
      exact Finset.card_image_of_injOn hinj
    have h := Finset.card_le_card hsub
    rw [hcard, Finset.card_sdiff_of_subset hes] at h
    have := Finset.card_le_card hes
    omega
  have run (n : ℕ) : ∀ R : Finset V, R.card = n →
      ∃ U ⊆ R, ∃ I ⊆ R,
        G.IsIndepSet (I : Set V) ∧
        (∀ i ∈ I, ∀ u ∈ U, i ≠ u ∧ ¬ G.Adj i u) ∧
        (∀ u ∈ U, t ≤ (N U u).card ∧ w * ((N U u).card : ℝ) ≤ 1) ∧
        score R ≤ score U + (t : ℝ) * I.card := by
    induction n using Nat.strong_induction_on
    rename_i n ih
    intro R hn
    by_cases high : ∃ v ∈ R, 1 < w * ((N R v).card : ℝ)
    · obtain ⟨v, hv, hh⟩ := high
      have hs : (R.erase v).card + 1 = R.card := by
        have hp := Finset.card_pos.mpr ⟨v, hv⟩
        have he := Finset.card_erase_of_mem hv
        omega
      obtain ⟨U, hu, I, hi, hind, hsep, hwin, hsc⟩ :=
        ih (R.erase v).card (by omega) (R.erase v) rfl
      refine ⟨U, fun _ hx => (Finset.mem_erase.mp (hu hx)).2,
        I, fun _ hx => (Finset.mem_erase.mp (hi hx)).2,
        hind, hsep, hwin, le_trans ?_ hsc⟩
      have hd : ((N R v).card : ℝ) + ((edges (R.erase v)).card : ℝ) ≤
          ((edges R).card : ℝ) := by exact_mod_cast lost R v hv
      have hs' : ((R.erase v).card : ℝ) + 1 = (R.card : ℝ) := by exact_mod_cast hs
      dsimp only [score]
      nlinarith only [mul_le_mul_of_nonneg_left hd hw, hs', hh]
    by_cases low : ∃ v ∈ R, (N R v).card < t
    · obtain ⟨v, hv, hl⟩ := low
      let B := insert v (N R v)
      let T := R \ B
      have hvN : v ∉ N R v := fun h => (Finset.mem_filter.mp h).2.ne rfl
      have hB : B ⊆ R := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hv
        · exact (Finset.mem_filter.mp hx).1
      have hBc : B.card = (N R v).card + 1 := by simp [B, hvN]
      have hT : T.card + B.card = R.card := by
        dsimp only [T]
        rw [Finset.card_sdiff_of_subset hB]
        have := Finset.card_le_card hB
        omega
      obtain ⟨U, hu, I, hi, hind, hsep, hwin, hsc⟩ :=
        ih T.card (by omega) T rfl
      have hTR : T ⊆ R := fun _ hx => (Finset.mem_sdiff.mp hx).1
      have fresh {y : V} (hy : y ∈ T) : v ≠ y ∧ ¬ G.Adj v y := by
        obtain ⟨hyR, hyB⟩ := Finset.mem_sdiff.mp hy
        constructor
        · rintro rfl
          exact hyB (Finset.mem_insert_self _ _)
        · exact fun h => hyB (Finset.mem_insert.mpr
            (Or.inr (Finset.mem_filter.mpr ⟨hyR, h⟩)))
      have hvi : v ∉ I := fun h => (fresh (hi h)).1 rfl
      refine ⟨U, fun _ hx => hTR (hu hx), insert v I, ?_, ?_, ?_, hwin, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hv
        · exact hTR (hi hx)
      · intro a ha b hb hab
        change a ∈ insert v I at ha
        change b ∈ insert v I at hb
        rcases Finset.mem_insert.mp ha with hav | haI
        · rcases Finset.mem_insert.mp hb with hbv | hbI
          · exact (hab (hav.trans hbv.symm)).elim
          · rw [hav]
            exact (fresh (hi hbI)).2
        · rcases Finset.mem_insert.mp hb with hbv | hbI
          · rw [hbv]
            exact fun h => (fresh (hi haI)).2 h.symm
          · exact hind haI hbI hab
      · intro i hi' u hu'
        rcases Finset.mem_insert.mp hi' with rfl | hi'
        · exact fresh (hu hu')
        · exact hsep i hi' u hu'
      · have hc : (R.card : ℝ) ≤ (T.card : ℝ) + (t : ℝ) := by
          exact_mod_cast (show R.card ≤ T.card + t by omega)
        have he : ((edges T).card : ℝ) ≤ ((edges R).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (emono hTR)
        have hsize : ((insert v I).card : ℝ) = (I.card : ℝ) + 1 := by simp [hvi]
        dsimp only [score] at hsc ⊢
        rw [hsize]
        nlinarith only [hsc, hc, mul_le_mul_of_nonneg_left he hw]
    · refine ⟨R, fun _ hx => hx, ∅, Finset.empty_subset _, ?_, ?_, ?_, ?_⟩
      · intro a ha
        change a ∈ (∅ : Finset V) at ha
        simp at ha
      · simp
      · intro u hu
        exact ⟨le_of_not_gt (fun h => low ⟨u, hu, h⟩),
          le_of_not_gt (fun h => high ⟨u, hu, h⟩)⟩
      · simp
  exact run S.card S rfl
```
