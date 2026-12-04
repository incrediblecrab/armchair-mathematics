```lean
/-- At the weighted budget `(L,q) = (3,3/2)`, a neutral upper face can fail
to be downward closed only if it contains this exact four-coordinate
restriction: without the center everything accepts; with the center, only
the singleton and the full set accept. -/
theorem neutral_face_return_claw {I : Type} [DecidableEq I]
    (g : Finset I → Bool) (U : Finset I)
    (hsmall : ∀ A ⊆ U, A.card ≤ 1 → g A = true)
    (hreject : ∀ A ⊆ U, g A = false →
      3 * (A.filter fun i => g (A.erase i) = true).card +
      2 * ((U \ A).filter fun i => g (insert i A) = true).card ≤ 6)
    (haccept : ∀ A ⊆ U, g A = true →
      (A.filter fun i => g (A.erase i) = false).card ≤ 3)
    (hreturn : ∃ S ⊆ U, g S = true ∧ ∃ B ⊆ S, g B = false) :
    ∃ S ⊆ U, S.card = 4 ∧ ∃ c ∈ S, ∀ A ⊆ S,
      g A = true ↔ c ∉ A ∨ A.card ≤ 1 ∨ A = S := by
  classical
  have ec {T : Finset I} {i : I} (hi : i ∈ T) :
      (T.erase i).card + 1 = T.card := by
    rw [Finset.card_erase_of_mem hi]
    have hp : 0 < T.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have away {A B : Finset I} {i : I} (h : A ⊆ B) (hn : i ∉ A) :
      A ⊆ B.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hj), h hj⟩
  have miss {A B : Finset I} (h : A ⊆ B) (hne : A ≠ B) :
      ∃ i ∈ B, i ∉ A := by
    by_contra! h'
    exact hne (Finset.ext fun i => ⟨fun hi => h hi, fun hi => h' i hi⟩)
  have doubleSub (T : Finset I) (i j : I) :
      (T.erase i).erase j ⊆ T.erase j := by
    intro k hk
    obtain ⟨hkj, hk'⟩ := Finset.mem_erase.mp hk
    exact Finset.mem_erase.mpr ⟨hkj, (Finset.mem_erase.mp hk').2⟩

  let Wit (n : ℕ) : Prop :=
    ∃ S : Finset I, S ⊆ U ∧ S.card = n ∧ g S = true ∧ ∃ B ⊆ S, g B = false
  have hex : ∃ n, Wit n := by
    obtain ⟨S, hS, hg, B, hB, hf⟩ := hreturn
    exact ⟨S.card, S, hS, rfl, hg, B, hB, hf⟩
  obtain ⟨S, hSU, hsize, hg, B, hBS, hB⟩ := Nat.find_spec hex
  have lower (i : I) (hi : i ∈ S) (ht : g (S.erase i) = true)
      (A : Finset I) (hA : A ⊆ S.erase i) : g A = true := by
    cases ha : g A with
    | true => rfl
    | false =>
      have hw : Wit (S.erase i).card :=
        ⟨S.erase i, (Finset.erase_subset _ _).trans hSU, rfl, ht, A, hA, ha⟩
      have hm := Nat.find_min' hex hw
      have he := ec hi
      omega

  -- A rejecting predecessor of S spends two units on the addition back to S.
  have bounce (i : I) (hi : i ∈ S) (hf : g (S.erase i) = false) :
      ((S.erase i).filter fun j => g ((S.erase i).erase j) = true).card ≤ 1 := by
    have hb := hreject (S.erase i) ((Finset.erase_subset _ _).trans hSU) hf
    have hm : i ∈ ((U \ S.erase i).filter fun j => g (insert j (S.erase i)) = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hSU hi, by simp⟩,
        by simpa only [Finset.insert_erase hi] using hg⟩
    have hp : 0 < ((U \ S.erase i).filter fun j => g (insert j (S.erase i)) = true).card :=
      Finset.card_pos.mpr ⟨i, hm⟩
    omega
  have hneBS : B ≠ S := by
    intro e
    simp [e, hg] at hB
  obtain ⟨v, hv, hvB⟩ := miss hBS hneBS
  have badV : g (S.erase v) = false := by
    cases he : g (S.erase v) with
    | false => rfl
    | true =>
      have h := lower v hv he B (away hBS hvB)
      simp [hB] at h
  have large : 3 ≤ (S.erase v).card := by
    by_contra! hn
    have hsub : S.erase v ⊆
        ((S.erase v).filter fun j => g ((S.erase v).erase j) = true) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨hj, hsmall _ ?_ ?_⟩
      · exact (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hSU)
      · have he := ec hj
        omega
    have hle := (Finset.card_le_card hsub).trans (bounce v hv badV)
    have ht := hsmall (S.erase v) ((Finset.erase_subset _ _).trans hSU) hle
    simp [badV] at ht

  let D := S.filter fun i => g (S.erase i) = false
  let E := S.filter fun i => g (S.erase i) = true
  have hun : D ∪ E = S := by
    ext i
    simp only [D, E, Finset.mem_union, Finset.mem_filter]
    cases g (S.erase i) <;> simp
  have hdj : Disjoint D E := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    have hf : g (S.erase i) = false := (Finset.mem_filter.mp hi).2
    have ht : g (S.erase i) = true := (Finset.mem_filter.mp hj).2
    simp [hf] at ht
  have hsum : D.card + E.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdj, hun]
  have hd : D.card ≤ 3 := haccept S hSU hg
  have he : E.card ≤ 1 := by
    have hsub : E ⊆ ((S.erase v).filter fun j => g ((S.erase v).erase j) = true) := by
      intro j hj
      have hjs : j ∈ S := (Finset.mem_filter.mp hj).1
      have ht : g (S.erase j) = true := (Finset.mem_filter.mp hj).2
      have hjv : j ≠ v := by
        rintro rfl
        simp [badV] at ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjv, hjs⟩,
        lower j hjs ht _ (doubleSub S v j)⟩
    exact (Finset.card_le_card hsub).trans (bounce v hv badV)
  have hfour : S.card = 4 := by
    have hv' := ec hv
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (show E.card = 1 by omega)
  have hcE : c ∈ E := by rw [hc]; simp
  have hcS : c ∈ S := (Finset.mem_filter.mp hcE).1
  have hgc : g (S.erase c) = true := (Finset.mem_filter.mp hcE).2
  refine ⟨S, hSU, hfour, c, hcS, ?_⟩
  intro A hAS
  constructor
  · intro ha
    by_cases hn : c ∉ A
    · exact Or.inl hn
    have hcA : c ∈ A := not_not.mp hn
    by_cases hs : A.card ≤ 1
    · exact Or.inr (Or.inl hs)
    apply Or.inr
    apply Or.inr
    by_contra hne
    obtain ⟨i, hi, hiA⟩ := miss hAS hne
    have hic : i ≠ c := by rintro rfl; exact hiA hcA
    have hAi : A ⊆ S.erase i := away hAS hiA
    have hfi : g (S.erase i) = false := by
      cases ht : g (S.erase i) with
      | false => rfl
      | true =>
        have hm : i ∈ E := Finset.mem_filter.mpr ⟨hi, ht⟩
        rw [hc] at hm
        exact (hic (Finset.mem_singleton.mp hm)).elim
    have hne' : A ≠ S.erase i := by
      intro e
      simp [e, hfi] at ha
    obtain ⟨j, hj, hjA⟩ := miss hAi hne'
    have hAij : A = (S.erase i).erase j := by
      apply Finset.eq_of_subset_of_card_le (away hAi hjA)
      have hei := ec hi
      have hej := ec hj
      omega
    have hjc : j ≠ c := by rintro rfl; exact hjA hcA
    have hsub : ({j, c} : Finset I) ⊆
        ((S.erase i).filter fun k => g ((S.erase i).erase k) = true) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with e | e
      · subst k
        exact Finset.mem_filter.mpr ⟨hj, hAij ▸ ha⟩
      · subst k
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hic, hcS⟩,
          lower c hcS hgc _ (doubleSub S i c)⟩
    have htwo := (Finset.card_le_card hsub).trans (bounce i hi hfi)
    simp [hjc] at htwo
  · rintro (hn | hs | e)
    · exact lower c hcS hgc A (away hAS hn)
    · exact hsmall A (hAS.trans hSU) hs
    · simpa only [e] using hg
```
