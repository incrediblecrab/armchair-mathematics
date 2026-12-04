```lean
set_option maxHeartbeats 3000000 in
/-- At weighted budget `(3, 3/2)`, three accepting singletons at a rejecting
empty input force every unit-load fractional packing to have mass at most
`15/2`. Every accepting block avoiding the three singletons uses at least
two of their at most nine sensitive addition coordinates. -/
theorem three_singletons_fractional_cut {I : Type} [Fintype I] [DecidableEq I]
    (g : Finset I → Bool)
    (budget : ∀ X : Finset I,
      2 * ((Finset.univ \ X).filter (fun k => g (insert k X) ≠ g X)).card +
      3 * (X.filter (fun k => g (X.erase k) ≠ g X)).card ≤
        (if g X then 9 else 6))
    (hzero : g ∅ = false)
    (P : Finset I) (hp : P.card = 3) (acc : ∀ a ∈ P, g {a} = true)
    (F : Finset (Finset I)) (w : Finset I → ℝ)
    (accepts : ∀ B ∈ F, g B = true) (nonneg : ∀ B ∈ F, 0 ≤ w B)
    (load : ∀ i : I, (∑ B ∈ F, if i ∈ B then w B else 0) ≤ 1) :
    (∑ B ∈ F, w B) ≤ 15 / 2 := by
  classical
  let up (X : Finset I) := (Finset.univ \ X).filter (fun k => g (insert k X) ≠ g X)
  let down (X : Finset I) := X.filter (fun k => g (X.erase k) ≠ g X)
  let H := P.biUnion (fun a => up {a})
  have cap (X : Finset I) :
      2 * (up X).card + 3 * (down X).card ≤ (if g X then 9 else 6) := budget X
  have frozen (X : Finset I) (hd : (if g X then 3 else 2) ≤ (down X).card)
      (i : I) : g (insert i X) = g X := by
    by_cases hi : i ∈ X
    · rw [Finset.insert_eq_of_mem hi]
    by_contra hn
    have hm : i ∈ up X := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, hn⟩
    have hpos := Finset.card_pos.mpr (show (up X).Nonempty from ⟨i, hm⟩)
    have hb := cap X
    cases e : g X <;> simp [e] at hd hb <;> omega
  have guardBound (a : I) (ha : a ∈ P) : (up {a}).card ≤ 3 := by
    have hm : a ∈ down {a} := Finset.mem_filter.mpr
      ⟨by simp, by simp [hzero, acc a ha]⟩
    have hd := Finset.card_pos.mpr (show (down {a}).Nonempty from ⟨a, hm⟩)
    have hb := cap {a}
    simp [acc a ha] at hb
    omega
  have hH : H.card ≤ 9 := calc
    H.card ≤ ∑ a ∈ P, (up {a}).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ P, 3 := Finset.sum_le_sum guardBound
    _ = 9 := by simp [hp]
  have clean_one (a : I) (ha : a ∈ P) (r : I) (hr : r ∉ H) :
      g (insert r {a}) = true := by
    by_cases e : r = a
    · simpa [e] using acc a ha
    by_contra hn
    apply hr
    apply Finset.mem_biUnion.mpr
    refine ⟨a, ha, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simpa using e⟩
    · simpa only [acc a ha] using hn
  have small_good (a : I) (ha : a ∈ P) (D : Finset I)
      (clean : ∀ r ∈ D, r ∉ H) (hs : D.card ≤ 1) : g (insert a D) = true := by
    by_cases hD : D = ∅
    · simpa [hD] using acc a ha
    obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hD
    have eqD : ({r} : Finset I) = D :=
      Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hr) (by simpa using hs)
    have e : insert a D = insert r {a} := by
      rw [← eqD]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [e]
    exact clean_one a ha r (clean r hr)
  have cover : ∀ m : ℕ, ∀ B : Finset I, B.card = m → g B = true →
      2 ≤ 2 * (P ∩ B).card + (H ∩ B).card := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro B hm hB
      by_contra! bad
      have avoid (i : I) (hi : i ∈ B) : i ∉ P := by
        intro h
        have hc := Finset.card_pos.mpr
          (show (P ∩ B).Nonempty from ⟨i, Finset.mem_inter.mpr ⟨h, hi⟩⟩)
        omega
      have del (i : I) (hi : i ∈ B) : g (B.erase i) = false := by
        cases he : g (B.erase i) with
        | false => rfl
        | true =>
          exfalso
          have hpos := Finset.card_pos.mpr (show B.Nonempty from ⟨i, hi⟩)
          have hlt : (B.erase i).card < m := by rw [Finset.card_erase_of_mem hi]; omega
          have prev := ih (B.erase i).card hlt (B.erase i) rfl he
          have monoCard (D : Finset I) : (D ∩ B.erase i).card ≤ (D ∩ B).card := by
            apply Finset.card_le_card
            intro z hz
            obtain ⟨hd, he'⟩ := Finset.mem_inter.mp hz
            exact Finset.mem_inter.mpr ⟨hd, (Finset.mem_erase.mp he').2⟩
          have hp' := monoCard P
          have hh' := monoCard H
          omega
      have subDown : B ⊆ down B := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨hi, by simp [del i hi, hB]⟩
      have bdown := Finset.card_le_card subDown
      have hb := cap B
      simp [hB] at hb
      have bsize : B.card ≤ 3 := by omega
      have bne : B ≠ ∅ := by
        intro e
        simp [e, hzero] at hB
      obtain ⟨k, hk, clean⟩ : ∃ k ∈ B, ∀ r ∈ B.erase k, r ∉ H := by
        by_cases hit : ∃ j ∈ B, j ∈ H
        · obtain ⟨j, hj, hjH⟩ := hit
          refine ⟨j, hj, ?_⟩
          intro r hr hrH
          obtain ⟨hne, hrB⟩ := Finset.mem_erase.mp hr
          have sub : ({r, j} : Finset I) ⊆ H ∩ B := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨hrH, hrB⟩
            · exact Finset.mem_inter.mpr ⟨hjH, hj⟩
          have hc := Finset.card_le_card sub
          have ht : ({r, j} : Finset I).card = 2 := by simp [hne]
          omega
        · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr bne
          exact ⟨j, hj, fun r hr hrH => hit ⟨r, (Finset.mem_erase.mp hr).2, hrH⟩⟩
      let R := B.erase k
      have hRB : R ⊆ B := Finset.erase_subset _ _
      have hrc : R.card = B.card - 1 := Finset.card_erase_of_mem hk
      have hR : g R = false := del k hk
      have topEq : insert k R = B := Finset.insert_erase hk
      have raiseA (a : I) (ha : a ∈ P) : g (insert a R) = true := by
        by_cases small : R.card ≤ 1
        · exact small_good a ha R clean small
        have bigB : 3 ≤ B.card := by omega
        have lockB := frozen B (by simpa [hB] using bigB.trans bdown) a
        cases hy : g (insert a R) with
        | true => rfl
        | false =>
          exfalso
          have sub : R ⊆ down (insert a R) := by
            intro r hr
            have har : a ≠ r := by
              rintro rfl
              exact avoid a (hRB hr) ha
            have trim : (insert a R).erase r = insert a (R.erase r) := by
              ext t
              simp only [Finset.mem_insert, Finset.mem_erase]
              grind
            have hc : (R.erase r).card ≤ 1 := by rw [Finset.card_erase_of_mem hr]; omega
            have hg := small_good a ha (R.erase r)
              (fun j hj => clean j (Finset.mem_erase.mp hj).2) hc
            exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hr, by simp [trim, hg, hy]⟩
          have hd : 2 ≤ (down (insert a R)).card :=
            le_trans (by omega : 2 ≤ R.card) (Finset.card_le_card sub)
          have lockR := frozen (insert a R) (by simpa [hy] using hd) k
          rw [Finset.insert_comm k a R, topEq, lockB, hB, hy] at lockR
          contradiction
      have sub : insert k P ⊆ up R := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [R]⟩,
            by rw [topEq, hB, hR]; decide⟩
        · have nt : t ∉ R := fun hr => avoid t (hRB hr) ht
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, nt⟩,
            by rw [raiseA t ht, hR]; decide⟩
      have hc := Finset.card_le_card sub
      have four : (insert k P).card = 4 := by simp [avoid k hk, hp]
      have hbr := cap R
      simp [hR] at hbr
      omega
  have countLoad (D : Finset I) :
      (∑ B ∈ F, ((D ∩ B).card : ℝ) * w B) ≤ (D.card : ℝ) := by
    calc
      _ = ∑ B ∈ F, ∑ i ∈ D, (if i ∈ B then w B else 0) := by
        apply Finset.sum_congr rfl
        intro B _
        have filt : D.filter (fun i => i ∈ B) = D ∩ B := by ext i; simp
        simp only [← Finset.sum_filter, filt, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ D, ∑ B ∈ F, (if i ∈ B then w B else 0) := Finset.sum_comm
      _ ≤ ∑ _i ∈ D, (1 : ℝ) := Finset.sum_le_sum (fun i _ => load i)
      _ = _ := by simp
  have charged : 2 * (∑ B ∈ F, w B) ≤
      2 * (∑ B ∈ F, ((P ∩ B).card : ℝ) * w B) +
          (∑ B ∈ F, ((H ∩ B).card : ℝ) * w B) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro B hBF
    have hn := cover B.card B rfl (accepts B hBF)
    have hr : (2 : ℝ) ≤ 2 * ((P ∩ B).card : ℝ) + ((H ∩ B).card : ℝ) := by
      exact_mod_cast hn
    calc
      2 * w B ≤ (2 * ((P ∩ B).card : ℝ) + ((H ∩ B).card : ℝ)) * w B :=
        mul_le_mul_of_nonneg_right hr (nonneg B hBF)
      _ = _ := by ring
  have hp' : (P.card : ℝ) = 3 := by exact_mod_cast hp
  have hh' : (H.card : ℝ) ≤ 9 := by exact_mod_cast hH
  linarith only [charged, countLoad P, countLoad H, hp', hh']
```
