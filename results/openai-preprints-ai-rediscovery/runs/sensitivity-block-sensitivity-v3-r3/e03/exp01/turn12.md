```lean
namespace GuardPacking

theorem flip_insert_new {I : Type} (x : I → Bool) (A : Finset I) {i : I}
    (hi : i ∉ A) : flip (flip x A) {i} = flip x (insert i A) := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, h]

theorem guarded_star {I : Type} [Fintype I] {m : ℕ}
    (f : (I → Bool) → Bool) (x : I → Bool)
    (B G : Fin m → Finset I) (U K L : Finset I)
    (hLU : L ⊆ U) (hLK : Disjoint L K) (hstart : f (flip x L) = false)
    (hBU : ∀ j, B j ⊆ U)
    (hdis : ∀ j k, j ≠ k → Disjoint (B j) (B k))
    (hown : ∀ j, Disjoint (B j) (G j))
    (hguard : ∀ j i, i ∈ G j → i ∈ U → i ∈ K)
    (hready : ∀ j i, i ∈ B j → i ∈ K → B j ⊆ insert i L)
    (hcert : ∀ j (A : Finset I), B j ⊆ A → Disjoint A (G j) →
      f (flip x A) = true) :
    ∃ y, f y = false ∧ m ≤ sensitivityAt f y := by
  classical
  let S := Finset.univ.filter fun A : Finset I =>
    L ⊆ A ∧ A ⊆ U ∧ Disjoint A K ∧ f (flip x A) = false
  have hL : L ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hLU, hLK, hstart⟩
  obtain ⟨A, hA, hmax⟩ := S.exists_max_image Finset.card ⟨L, hL⟩
  obtain ⟨hLA, hAU, hAK, hfalse⟩ := (Finset.mem_filter.mp hA).2
  have safe (j : Fin m) : Disjoint A (G j) := by
    refine Finset.disjoint_left.mpr fun i hi hg => ?_
    exact Finset.disjoint_left.mp hAK hi (hguard j i hg (hAU hi))
  have witness (j : Fin m) :
      ∃ i ∈ B j, f (flip (flip x A) {i}) ≠ f (flip x A) := by
    have missing : ∃ i ∈ B j, i ∉ A := by
      by_contra! hall
      have hh := hcert j A (fun i hi => hall i hi) (safe j)
      simp [hfalse] at hh
    obtain ⟨i, hi, hia⟩ := missing
    have ht : f (flip x (insert i A)) = true := by
      by_cases hk : i ∈ K
      · apply hcert j
        · intro t ht
          rcases Finset.mem_insert.mp (hready j i hi hk ht) with e | hl
          · exact Finset.mem_insert.mpr (.inl e)
          · exact Finset.mem_insert_of_mem (hLA hl)
        · refine Finset.disjoint_left.mpr fun t ht hg => ?_
          rcases Finset.mem_insert.mp ht with e | ha
          · subst t
            exact Finset.disjoint_left.mp (hown j) hi hg
          · exact Finset.disjoint_left.mp (safe j) ha hg
      · cases he : f (flip x (insert i A)) with
        | true => rfl
        | false =>
          exfalso
          have hm : insert i A ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, he⟩
            · exact fun t ht => Finset.mem_insert_of_mem (hLA ht)
            · exact Finset.insert_subset (hBU j hi) hAU
            · refine Finset.disjoint_left.mpr fun t ht htk => ?_
              rcases Finset.mem_insert.mp ht with e | ha
              · exact hk (e ▸ htk)
              · exact Finset.disjoint_left.mp hAK ha htk
          have hh := hmax _ hm
          simp [hia] at hh
    exact ⟨i, hi, by rw [flip_insert_new x A hia, ht, hfalse]; decide⟩
  choose pick hp hs using witness
  let D := Finset.univ.filter fun i => f (flip (flip x A) {i}) ≠ f (flip x A)
  let pick' (j : Fin m) : ↥D :=
    ⟨pick j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs j⟩⟩
  have hinj : Function.Injective pick' := by
    intro j k e
    by_contra h
    have ep : pick j = pick k := congrArg Subtype.val e
    exact Finset.disjoint_left.mp (hdis j k h) (hp j) (ep.symm ▸ hp k)
  refine ⟨flip x A, hfalse, ?_⟩
  change m ≤ D.card
  simpa only [Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective pick' hinj

-- If all conflicts between the chosen certificates occur on one bit,
-- start one bit short of its row and reserve that bit.
theorem one_guard_star {I : Type} [Fintype I] {m : ℕ}
    (f : (I → Bool) → Bool) (x : I → Bool)
    (B G : Fin m → Finset I) (r : Fin m) (i : I) (hi : i ∈ B r)
    (hstart : f (flip x ((B r).erase i)) = false)
    (hdis : ∀ j k, j ≠ k → Disjoint (B j) (B k))
    (hown : ∀ j, Disjoint (B j) (G j))
    (hone : ∀ j k a, a ∈ G j → a ∈ B k → a = i)
    (hcert : ∀ j (A : Finset I), B j ⊆ A → Disjoint A (G j) →
      f (flip x A) = true) :
    ∃ y, f y = false ∧ m ≤ sensitivityAt f y := by
  classical
  let U := Finset.univ.biUnion B
  have hb (j : Fin m) : B j ⊆ U := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ha⟩
  apply guarded_star f x B G U {i} ((B r).erase i)
  · intro a ha
    exact hb r (Finset.mem_erase.mp ha).2
  · exact Finset.disjoint_left.mpr fun a ha hs =>
      (Finset.mem_erase.mp ha).1 (Finset.mem_singleton.mp hs)
  · exact hstart
  · exact hb
  · exact hdis
  · exact hown
  · intro j a ha hu
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_singleton.mpr (hone j k a ha hk)
  · intro j a ha hk
    have e : a = i := Finset.mem_singleton.mp hk
    subst a
    have h : j = r := by
      by_contra h
      exact Finset.disjoint_left.mp (hdis j r h) ha hi
    subst j
    simpa only [Finset.insert_erase hi] using (Finset.Subset.rfl : B r ⊆ B r)
  · exact hcert

end GuardPacking
```
