```lean
/-- At the weighted budget `(3,3/2)`, a zero-certificate larger than nine
forces a restriction on seven or eight coordinates tiled by disjoint
accepting singletons and pairs (take `k = 6`). -/
theorem short_packing_or_zero_certificate {I : Type} [DecidableEq I]
    (g : Finset I → Bool) (U : Finset I) (k : ℕ) (hzero : g ∅ = false)
    (h₀ : ∀ A ⊆ U, g A = false →
      3 * (A.filter fun i => g (A.erase i) = true).card +
      2 * ((U \ A).filter fun i => g (insert i A) = true).card ≤ 6)
    (h₁ : ∀ A ⊆ U, g A = true →
      3 * (A.filter fun i => g (A.erase i) = false).card +
      2 * ((U \ A).filter fun i => g (insert i A) = false).card ≤ 9) :
    (∃ C ⊆ U, C.card ≤ k + 3 ∧ ∀ A ⊆ U \ C, g A = false) ∨
    ∃ T ⊆ U, k < T.card ∧ T.card ≤ k + 2 ∧
      ∃ F : Finset (Finset I), T = F.biUnion id ∧
        (∀ A ∈ F, g A = true ∧ A.card ≤ 2) ∧
        (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B) := by
  classical
  let Pack (T : Finset I) : Prop :=
    ∃ F : Finset (Finset I), T = F.biUnion id ∧
      (∀ A ∈ F, g A = true ∧ A.card ≤ 2) ∧
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B)
  let cand := U.powerset.filter fun T => T.card ≤ k + 2 ∧ Pack T
  have memCand (T : Finset I) :
      T ∈ cand ↔ T ⊆ U ∧ T.card ≤ k + 2 ∧ Pack T := by simp [cand]
  have emptyPack : Pack ∅ := ⟨∅, by simp, by simp, by simp⟩
  have hne : cand.Nonempty :=
    ⟨∅, (memCand _).mpr ⟨Finset.empty_subset _, by simp, emptyPack⟩⟩
  obtain ⟨T, hmT, hmax⟩ := Finset.exists_max_image cand (fun T => T.card) hne
  obtain ⟨hTU, hcap, hp⟩ := (memCand T).mp hmT
  by_cases hk : k < T.card
  · exact Or.inr ⟨T, hTU, hk, hcap, hp⟩
  let R := U \ T
  have hRU : R ⊆ U := fun _ hi => (Finset.mem_sdiff.mp hi).1
  have short (A : Finset I) (hAR : A ⊆ R) (ha2 : A.card ≤ 2) : g A = false := by
    cases ha : g A with
    | false => rfl
    | true =>
      exfalso
      have ha0 : 0 < A.card := by
        by_contra! hz
        have he : A = ∅ := Finset.card_eq_zero.mp (by omega)
        simp [he, hzero] at ha
      have hd : Disjoint A T :=
        Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp (hAR hi)).2
      have hcard := Finset.card_union_of_disjoint hd
      obtain ⟨F, heq, hF, hdis⟩ := hp
      have hFT {B : Finset I} (hb : B ∈ F) : B ⊆ T := by
        intro j hj
        rw [heq]
        exact Finset.mem_biUnion.mpr ⟨B, hb, hj⟩
      have hdF {B : Finset I} (hb : B ∈ F) : Disjoint A B :=
        Finset.disjoint_left.mpr fun _ hi hj => Finset.disjoint_left.mp hd hi (hFT hb hj)
      have hnew : Pack (A ∪ T) := by
        refine ⟨insert A F, ?_, ?_, ?_⟩
        · rw [heq]
          simp
        · intro B hb
          rcases Finset.mem_insert.mp hb with e | e
          · subst B
            exact ⟨ha, ha2⟩
          · exact hF B e
        · intro B hb C hc hbc
          rcases Finset.mem_insert.mp hb with eb | eb
          · subst B
            rcases Finset.mem_insert.mp hc with ec | ec
            · exact (hbc ec.symm).elim
            · exact hdF ec
          · rcases Finset.mem_insert.mp hc with ec | ec
            · subst C
              exact (hdF eb).symm
            · exact hdis B eb C ec hbc
      have hh := hmax (A ∪ T) ((memCand _).mpr
        ⟨Finset.union_subset (hAR.trans hRU) hTU, by omega, hnew⟩)
      change (A ∪ T).card ≤ T.card at hh
      omega

  let Z := R.powerset.filter fun A => g A = false
  have memZ (A : Finset I) : A ∈ Z ↔ A ⊆ R ∧ g A = false := by simp [Z]
  obtain ⟨H, hmH, hmaxH⟩ := Finset.exists_max_image Z (fun A => A.card)
    (show Z.Nonempty from ⟨∅, (memZ _).mpr ⟨Finset.empty_subset _, hzero⟩⟩)
  obtain ⟨hHR, hH⟩ := (memZ H).mp hmH
  have tail : R \ H ⊆ ((U \ H).filter fun i => g (insert i H) = true) := by
    intro i hi
    obtain ⟨hiR, hiH⟩ := Finset.mem_sdiff.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hRU hiR, hiH⟩, ?_⟩
    cases hv : g (insert i H) with
    | true => rfl
    | false =>
      have hh := hmaxH (insert i H) ((memZ _).mpr
        ⟨Finset.insert_subset_iff.mpr ⟨hiR, hHR⟩, hv⟩)
      change (insert i H).card ≤ H.card at hh
      simp [hiH] at hh
  have htail : (R \ H).card ≤ 3 := by
    have := Finset.card_le_card tail
    have := h₀ H (hHR.trans hRU) hH
    omega

  -- A smallest rejecting set above an accepting set cannot occur in H.
  have neutral (A : Finset I) (hAH : A ⊆ H) : g A = false := by
    cases ha : g A with
    | false => rfl
    | true =>
      exfalso
      let Bad (n : ℕ) := ∃ S : Finset I, S ⊆ H ∧ S.card = n ∧
        g S = false ∧ ∃ B ⊆ S, g B = true
      have hex : ∃ n, Bad n := ⟨H.card, H, Finset.Subset.rfl, rfl, hH, A, hAH, ha⟩
      obtain ⟨S, hSH, hsize, hf, B, hBS, hb⟩ := Nat.find_spec hex
      have hSU := (hSH.trans hHR).trans hRU
      have liftPred (j : I) (hj : j ∈ S) (E : Finset I)
          (hE : E ⊆ S.erase j) (ht : g E = true) : g (S.erase j) = true := by
        cases he : g (S.erase j) with
        | true => rfl
        | false =>
          have hw : Bad (S.erase j).card :=
            ⟨_, (Finset.erase_subset _ _).trans hSH, rfl, he, E, hE, ht⟩
          have hm := Nat.find_min' hex hw
          rw [Finset.card_erase_of_mem hj] at hm
          have hs := Finset.card_pos.mpr (show S.Nonempty from ⟨j, hj⟩)
          omega
      obtain ⟨i, hiS, hiB⟩ : ∃ i ∈ S, i ∉ B := by
        by_contra! hall
        have he : B = S := Finset.ext fun j => ⟨fun hj => hBS hj, fun hj => hall j hj⟩
        simp [he, hf] at hb
      let V := S.erase i
      have hVS : V ⊆ S := Finset.erase_subset _ _
      have hVR := (hVS.trans hSH).trans hHR
      have ht : g V = true := liftPred i hiS B
        (fun j hj => Finset.mem_erase.mpr ⟨fun e => hiB (e ▸ hj), hBS hj⟩) hb
      let D := S.filter fun j => g (S.erase j) = true
      have hd : D.card ≤ 2 := by
        have := h₀ S hSU hf
        dsimp only [D]
        omega
      have hiD : i ∈ D := Finset.mem_filter.mpr ⟨hiS, ht⟩
      let yes := V.filter fun j => g (V.erase j) = true
      let no := V.filter fun j => g (V.erase j) = false
      have hyes : yes ⊆ D.erase i := by
        intro j hj
        obtain ⟨hjV, he⟩ := Finset.mem_filter.mp hj
        obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hjV
        refine Finset.mem_erase.mpr ⟨hji, Finset.mem_filter.mpr ⟨hjS, ?_⟩⟩
        apply liftPred j hjS (V.erase j) _ he
        intro v hv
        obtain ⟨hvj, hvV⟩ := Finset.mem_erase.mp hv
        exact Finset.mem_erase.mpr ⟨hvj, hVS hvV⟩
      have hy : yes.card ≤ 1 := by
        have hh := Finset.card_le_card hyes
        rw [Finset.card_erase_of_mem hiD] at hh
        omega
      have hn : no.card ≤ 2 := by
        have hh := h₁ V (hVR.trans hRU) ht
        have hm : i ∈ ((U \ V).filter fun j => g (insert j V) = false) :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hSU hiS, by simp [V]⟩,
            by simpa only [V, Finset.insert_erase hiS] using hf⟩
        have hh' := Finset.card_pos.mpr (Finset.nonempty_of_mem hm)
        dsimp only [no]
        omega
      have hcov : V ⊆ yes ∪ no := by
        intro j hj
        cases he : g (V.erase j) with
        | false => exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hj, he⟩))
        | true => exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hj, he⟩))
      have hthree : V.card ≤ 3 := by
        have hh := (Finset.card_le_card hcov).trans (Finset.card_union_le yes no)
        omega
      have hall : V ⊆ no := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨hj, short _ ((Finset.erase_subset _ _).trans hVR) ?_⟩
        rw [Finset.card_erase_of_mem hj]
        omega
      have hh := short V hVR ((Finset.card_le_card hall).trans hn)
      simp [ht] at hh

  refine Or.inl ⟨T ∪ (R \ H), Finset.union_subset hTU
    (fun _ hi => hRU (Finset.mem_sdiff.mp hi).1), ?_, ?_⟩
  · have := Finset.card_union_le T (R \ H)
    omega
  · intro A hA
    apply neutral A
    intro i hi
    obtain ⟨hiU, hiC⟩ := Finset.mem_sdiff.mp (hA hi)
    have hiR : i ∈ R := Finset.mem_sdiff.mpr ⟨hiU, fun h => hiC (Finset.mem_union_left _ h)⟩
    by_contra hiH
    exact hiC (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hiR, hiH⟩))
```
