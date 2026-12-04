```lean
def q2Guards {I : Type*} [Fintype I] [DecidableEq I]
    (g : Finset I → Bool) (A : Finset I) : Finset I :=
  Finset.univ.filter fun i => g (insert i A) = false

private theorem q2_fill {I : Type*} [DecidableEq I] (g : Finset I → Bool)
    (hd : ∀ S, g S = false → (S.filter fun i => g (S.erase i) = true).card ≤ 1)
    (X U : Finset I) (hx : g X = true)
    (hu : ∀ i ∈ U, g (insert i X) = true) : g (X ∪ U) = true := by
  classical
  induction U using Finset.induction_on generalizing X with
  | empty => simpa using hx
  | @insert i U hi ih =>
    have hix := hu i (Finset.mem_insert_self i U)
    have step (k : I) (hk : k ∈ U) : g (insert k (insert i X)) = true := by
      have hki : k ≠ i := fun e => hi (e ▸ hk)
      have hkx := hu k (Finset.mem_insert_of_mem hk)
      by_cases hiX : i ∈ X
      · simpa [Finset.insert_eq_of_mem hiX] using hkx
      by_cases hkX : k ∈ X
      · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hkX : k ∈ insert i X)]
        exact hix
      let S := insert k (insert i X)
      change g S = true
      cases he : g S with
      | true => rfl
      | false =>
        exfalso
        have ei : S.erase i = insert k X := by
          ext a
          simp only [S, Finset.mem_erase, Finset.mem_insert]
          grind
        have ek : S.erase k = insert i X := by
          ext a
          simp only [S, Finset.mem_erase, Finset.mem_insert]
          grind
        have hpair : ({i, k} : Finset I) ⊆ S.filter (fun a => g (S.erase a) = true) := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact Finset.mem_filter.mpr ⟨by simp [S], ei ▸ hkx⟩
          · obtain rfl := Finset.mem_singleton.mp ha
            exact Finset.mem_filter.mpr ⟨by simp [S], ek ▸ hix⟩
        have hle := Finset.card_le_card hpair
        have hc : ({i, k} : Finset I).card = 2 := by simp [Ne.symm hki]
        have := hd S he
        omega
    have heq : X ∪ insert i U = insert i X ∪ U := by
      ext a
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [heq]
    exact ih (X := insert i X) hix step

/-- At budget `(L,q) = (3,2)`, each sensitive addition at an accepting
endpoint gives a transversal. Every accepting block either meets `H` or
has a guard on the fixed positive coordinates `insert j A`. The cost of
`H` is at most the number of guards of `A`, not the ambient dimension. -/
theorem q2_guard_transversal {I : Type*} [Fintype I] [DecidableEq I]
    (g : Finset I → Bool)
    (budget : ∀ S, g S = false →
      (Finset.univ.filter fun i => g (insert i S) = true).card +
      2 * (S.filter fun i => g (S.erase i) = true).card ≤ 3)
    (A : Finset I) (hA : g A = true) (j : I) (hj : j ∈ q2Guards g A) :
    ∃ H : Finset I, H.card ≤ (q2Guards g A).card ∧
      ∀ B : Finset I, g B = true → Disjoint B H →
        ∃ i ∈ insert j A, i ∈ q2Guards g B := by
  classical
  have hd (S : Finset I) (hs : g S = false) :
      (S.filter fun i => g (S.erase i) = true).card ≤ 1 := by
    have := budget S hs
    omega
  have nonguard {B : Finset I} {i : I} (hi : i ∉ q2Guards g B) :
      g (insert i B) = true := by
    cases he : g (insert i B) <;> simp_all [q2Guards]
  let N := q2Guards g A
  let D := Finset.univ \ N
  have hjN : j ∈ N := hj
  have hAD : A ⊆ D := by
    intro i hi
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simp [N, q2Guards, Finset.insert_eq_of_mem hi, hA]
  have good (Y : Finset I) (ha : A ⊆ Y) (hy : Y ⊆ D) : g Y = true := by
    have hh := q2_fill g hd A Y hA
      (fun i hi => nonguard (Finset.mem_sdiff.mp (hy hi)).2)
    rwa [Finset.union_eq_right.mpr ha] at hh
  let F := D.powerset.filter fun S => A ⊆ S ∧ g (insert j S) = false
  have hja : g (insert j A) = false := (Finset.mem_filter.mp hj).2
  have hAF : A ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hAD, Finset.Subset.rfl, hja⟩
  obtain ⟨T, ht, hmax⟩ :=
    Finset.exists_max_image F (fun S : Finset I => S.card) ⟨A, hAF⟩
  obtain ⟨htD, hAT, htfalse⟩ := Finset.mem_filter.mp ht
  have hTD : T ⊆ D := Finset.mem_powerset.mp htD
  have hjT : j ∉ T := fun h => (Finset.mem_sdiff.mp (hTD h)).2 hjN
  let V := Finset.univ.filter fun i => g (insert i (insert j T)) = true
  have hV : V.card ≤ 1 := by
    have hm : j ∈ (insert j T).filter (fun i => g ((insert j T).erase i) = true) := by
      apply Finset.mem_filter.mpr
      exact ⟨by simp, by simpa [hjT] using good T hAT hTD⟩
    have hp := Finset.card_pos.mpr ⟨j, hm⟩
    have hb := budget (insert j T) htfalse
    dsimp only [V]
    omega
  let H := N.erase j ∪ V
  refine ⟨H, ?_, ?_⟩
  · have h1 := Finset.card_union_le (N.erase j) V
    have h2 := Finset.card_erase_add_one hjN
    change (N.erase j ∪ V).card ≤ N.card
    omega
  · have cover (i : I) (hi : i ∉ insert j T) : i ∈ H := by
      have hne : i ≠ j := by
        intro e
        subst i
        simp at hi
      have hiT : i ∉ T := fun h => hi (Finset.mem_insert_of_mem h)
      by_cases hin : i ∈ N
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hne, hin⟩))
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have htop : g (insert j (insert i T)) = true := by
        cases he : g (insert j (insert i T)) with
        | true => rfl
        | false =>
          exfalso
          have hDT : insert i T ⊆ D := by
            intro a ha
            rcases Finset.mem_insert.mp ha with rfl | ha
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hin⟩
            · exact hTD ha
          have hf : insert i T ∈ F := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr hDT, fun a ha => Finset.mem_insert_of_mem (hAT ha), he⟩
          have hle := hmax _ hf
          simpa [hiT] using hle
      simpa only [Finset.insert_comm] using htop
    intro B hB hdis
    by_contra! hnone
    have hBT : B ⊆ insert j T := by
      intro i hi
      by_contra h
      exact Finset.disjoint_left.mp hdis hi (cover i h)
    have hbpos : g (B ∪ insert j A) = true :=
      q2_fill g hd B (insert j A) hB (fun i hi => nonguard (hnone i hi))
    let Y := (B ∪ A).erase j
    have hAY : A ⊆ Y := by
      intro i hi
      apply Finset.mem_erase.mpr
      exact ⟨fun e => hjT (e ▸ hAT hi), Finset.mem_union.mpr (Or.inr hi)⟩
    have hYT : Y ⊆ T := by
      intro i hi
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
      rcases Finset.mem_union.mp hmem with hb | ha
      · exact (Finset.mem_insert.mp (hBT hb)).resolve_left hne
      · exact hAT ha
    have hYj : insert j Y = B ∪ insert j A := by
      ext i
      simp only [Y, Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
      by_cases h : i = j <;> tauto
    have hs (i : I) (hi : i ∈ insert j T) : g (insert i Y) = true := by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa only [hYj] using hbpos
      · apply good
        · exact fun a ha => Finset.mem_insert_of_mem (hAY ha)
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hTD hi
          · exact hTD (hYT ha)
    have hy := q2_fill g hd Y (insert j T) (good Y hAY (hYT.trans hTD)) hs
    have hsub : Y ⊆ insert j T := fun a ha => Finset.mem_insert_of_mem (hYT ha)
    rw [Finset.union_eq_right.mpr hsub, htfalse] at hy
    contradiction
```
