```lean
set_option maxHeartbeats 0 in
theorem good_child_at_five {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) (hmin : ∀ a, 5 ≤ (firstNeighbors r a).card)
    (v : V) (hv : (firstNeighbors r v).card = 5)
    (hv₂ : (secondNeighbors r v).card < 5) :
    ∃ a ∈ firstNeighbors r v,
      (firstNeighbors r a).card ≤ (secondNeighbors r a).card := by
  classical
  by_contra! bad
  let F := firstNeighbors r
  let U (i : V) := F i ∪ secondNeighbors r i
  let A := F v
  let B := secondNeighbors r v
  let D (i : V) := F i ∩ A
  let C (i : V) := F i ∩ B
  let H (i : V) := D i ∪ (D i).biUnion D
  let E (X Y : Finset V) : ℕ := ∑ i ∈ X, (F i ∩ Y).card
  have hA : A.card = 5 := hv
  have hB : B.card ≤ 4 := Nat.le_of_lt_succ hv₂
  have nei (i j : V) : j ∈ F i ↔ r i j := by simp [F, firstNeighbors]
  have dis (i : V) : Disjoint (F i) (secondNeighbors r i) := by
    apply Finset.disjoint_left.mpr
    intro j hj hs
    have hm : j ≠ i ∧ ¬ r i j ∧ ∃ u, r i u ∧ r u j := by
      simpa [secondNeighbors] using hs
    exact hm.2.1 ((nei i j).mp hj)
  have cover (i j : V) (hj : j ∈ F i) : F j ⊆ U i := by
    intro k hk
    by_cases h : k ∈ F i
    · exact Finset.mem_union_left _ h
    have hij := (nei i j).mp hj
    have hjk := (nei j k).mp hk
    have hki : k ≠ i := by
      rintro rfl
      exact hr.asymmetric hij hjk
    have hn : ¬ r i k := fun he => h ((nei i k).mpr he)
    apply Finset.mem_union_right
    simpa only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] using
      (show k ≠ i ∧ ¬ r i k ∧ ∃ u, r i u ∧ r u k from ⟨hki, hn, j, hij, hjk⟩)
  have ds (i : V) : D i ⊆ A := fun _ h => (Finset.mem_inter.mp h).2
  have cs (i : V) : C i ⊆ B := fun _ h => (Finset.mem_inter.mp h).2
  have cmax (i : V) : (C i).card ≤ 4 := (Finset.card_le_card (cs i)).trans hB
  have parts (i : V) (hi : i ∈ A) : (F i).card = (D i).card + (C i).card := by
    have he : F i = D i ∪ C i := by
      ext k
      constructor
      · intro hk
        rcases Finset.mem_union.mp (cover v i hi hk) with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hk, ha⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hk, hb⟩)
      · intro hk
        rcases Finset.mem_union.mp hk with hd | hc
        · exact (Finset.mem_inter.mp hd).1
        · exact (Finset.mem_inter.mp hc).1
    have hd : Disjoint (D i) (C i) := Finset.disjoint_left.mpr fun k hk hc =>
      Finset.disjoint_left.mp (dis v) (ds i hk) (cs i hc)
    exact (congrArg Finset.card he).trans (Finset.card_union_of_disjoint hd)
  have small_ball (i : V) (hi : i ∈ A) :
      (U i).card < 2 * ((D i).card + (C i).card) := by
    have he : (U i).card = (F i).card + (secondNeighbors r i).card :=
      Finset.card_union_of_disjoint (dis i)
    have hb : (secondNeighbors r i).card < (F i).card := bad i hi
    have hp := parts i hi
    omega

  -- Count both directions across a pair of sets, reserving the diagonal for loops.
  have matrix_form (X Y : Finset V) :
      E X Y = ∑ i ∈ X, ∑ j ∈ Y, if r i j then (1 : ℕ) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    have he : Y.filter (r i) = F i ∩ Y := by
      ext j
      simp [F, firstNeighbors, and_comm]
    rw [← Finset.sum_filter, he] <;> simp [nsmul_eq_mul]
  have pair_bound (X Y : Finset V) :
      E X Y + E Y X + (∑ i ∈ X, ∑ j ∈ Y, if i = j then (1 : ℕ) else 0) ≤
        X.card * Y.card := by
    have flip : E Y X = ∑ i ∈ X, ∑ j ∈ Y, if r j i then (1 : ℕ) else 0 := by
      rw [matrix_form Y X]
      exact Finset.sum_comm
    rw [matrix_form X Y, flip]
    calc
      _ = ∑ i ∈ X, ∑ j ∈ Y, ((if r i j then (1 : ℕ) else 0) +
          (if r j i then 1 else 0) + (if i = j then 1 else 0)) := by
            simp only [Finset.sum_add_distrib]
      _ ≤ ∑ _i ∈ X, ∑ _j ∈ Y, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        by_cases he : i = j
        · subst j
          simp [hr.loopless i]
        by_cases ha : r i j
        · simp [he, ha, hr.asymmetric ha]
        · by_cases hb : r j i <;> simp [he, ha, hb]
      _ = _ := by simp [nsmul_eq_mul]
  have cross (X Y : Finset V) : E X Y + E Y X ≤ X.card * Y.card := by
    have h := pair_bound X Y
    omega
  have internal (X : Finset V) : 2 * E X X + X.card ≤ X.card * X.card := by
    have he : (∑ i ∈ X, ∑ j ∈ X, if i = j then (1 : ℕ) else 0) = X.card := calc
      _ = ∑ _i ∈ X, (1 : ℕ) := Finset.sum_congr rfl fun i hi => by simp [hi]
      _ = _ := by simp
    have hp := pair_bound X X
    rw [he] at hp
    simpa only [two_mul] using hp
  have emono {X X' Y Y' : Finset V} (hx : X ⊆ X') (hy : Y ⊆ Y') :
      E X Y ≤ E X' Y' := calc
    _ ≤ ∑ i ∈ X, (F i ∩ Y').card := Finset.sum_le_sum fun i _ =>
      Finset.card_le_card (by
        intro j hj
        exact Finset.mem_inter.mpr
          ⟨(Finset.mem_inter.mp hj).1, hy (Finset.mem_inter.mp hj).2⟩)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => Nat.zero_le _)
  have eaa : E A A ≤ 10 := by
    have hh := internal A
    rw [hA] at hh
    omega
  have eba : E B A ≤ 5 := by
    have hs : A.card * 5 ≤ E A A + E A B := calc
      _ = ∑ _i ∈ A, (5 : ℕ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ A, (F i).card := Finset.sum_le_sum fun i _ => hmin i
      _ = _ := by
        change (∑ i ∈ A, (F i).card) = (∑ i ∈ A, (D i).card) + ∑ i ∈ A, (C i).card
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi => parts i hi
    have hh := cross A B
    rw [hA] at hh hs
    omega
  have hsub (i : V) : H i ⊆ A := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact ds i h
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp h
    exact ds a ha
  have hball (i : V) : H i ⊆ U i := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).1
    obtain ⟨a, ha, hz⟩ := Finset.mem_biUnion.mp h
    exact cover i a (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hz).1

  -- Each child in C i needs five targets in U i. Count how many must
  -- lie in the two disjoint, already occupied sets H i and C i.
  have local_count (i : V) :
      (C i).card * (5 + (H i).card + (C i).card) ≤
        E (C i) (H i) + E (C i) (C i) + (C i).card * (U i).card := by
    have dhc : Disjoint (H i) (C i) := Finset.disjoint_left.mpr fun z hz hc =>
      Finset.disjoint_left.mp (dis v) (hsub i hz) (cs i hc)
    have bound (j : V) (hj : j ∈ C i) :
        5 + (H i).card + (C i).card ≤
          (F j ∩ H i).card + (F j ∩ C i).card + (U i).card := by
      have hin : F j ∪ (H i ∪ C i) ⊆ U i := by
        intro z hz
        rcases Finset.mem_union.mp hz with hf | h
        · exact cover i j (Finset.mem_inter.mp hj).1 hf
        rcases Finset.mem_union.mp h with hh | hc
        · exact hball i hh
        · exact Finset.mem_union_left _ (Finset.mem_inter.mp hc).1
      have he : F j ∩ (H i ∪ C i) = (F j ∩ H i) ∪ (F j ∩ C i) := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_union]
        tauto
      have hu := Finset.card_union_add_card_inter (F j) (H i ∪ C i)
      rw [Finset.card_union_of_disjoint dhc, he] at hu
      have h₁ := Finset.card_le_card hin
      have h₂ := Finset.card_union_le (F j ∩ H i) (F j ∩ C i)
      have h₃ : 5 ≤ (F j).card := hmin j
      omega
    calc
      _ = ∑ _j ∈ C i, (5 + (H i).card + (C i).card) := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ C i, ((F j ∩ H i).card + (F j ∩ C i).card + (U i).card) :=
        Finset.sum_le_sum fun j hj => bound j hj
      _ = _ := by simp [E, Finset.sum_add_distrib, nsmul_eq_mul]
  have misses (i : V) (q : ℕ) (hq : ∀ a ∈ H i, q ≤ (C a).card) :
      E (C i) (H i) + (H i).card * q ≤ (H i).card * 4 := by
    have hs : (H i).card * q ≤ E (H i) B := calc
      _ = ∑ _a ∈ H i, q := by simp [nsmul_eq_mul]
      _ ≤ ∑ a ∈ H i, (C a).card := Finset.sum_le_sum hq
      _ = _ := rfl
    have hm : E (C i) (H i) ≤ E B (H i) := emono (cs i) (fun _ h => h)
    have hc := cross (H i) B
    have hb := Nat.mul_le_mul_left (H i).card hB
    omega
  have dpos (i : V) (hi : i ∈ A) : 1 ≤ (D i).card := by
    have hp := parts i hi
    have hc := cmax i
    have hm : 5 ≤ (F i).card := hmin i
    omega
  have four (i : V) (hi : i ∈ A) (hd : (D i).card = 1) : (C i).card = 4 := by
    have hp := parts i hi
    have hc := cmax i
    have hm : 5 ≤ (F i).card := hmin i
    omega
  have hsingle (i k : V) (hk : D i = {k}) : (H i).card = (D k).card + 1 := by
    have hn : k ∉ D k := fun h => hr.loopless k ((nei k k).mp (Finset.mem_inter.mp h).1)
    simp [H, hk, hn]

  -- A vertex with just one successor inside A forces that successor
  -- to have just one as well: there are only five arcs from B back to A.
  have next_one (i k : V) (hi : i ∈ A) (hk : D i = {k}) : (D k).card = 1 := by
    have hki : k ∈ D i := by simp [hk]
    have hd : (D i).card = 1 := by simp [hk]
    have hc := four i hi hd
    have hg : E (C i) (H i) ≤ 5 := (emono (cs i) (hsub i)).trans eba
    have hl := local_count i
    have he := internal (C i)
    have hb := small_ball i hi
    have hh := hsingle i k hk
    have hp := dpos k (ds i hki)
    rw [hc] at hl he hb
    omega
  have dtwo (i : V) (hi : i ∈ A) : 2 ≤ (D i).card := by
    by_contra! hn
    have hd : (D i).card = 1 := by
      have hp := dpos i hi
      omega
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hd
    have hka : k ∈ A := ds i (by simp [hk])
    have hdk := next_one i k hi hk
    obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hdk
    have hla : l ∈ A := ds k (by simp [hl])
    have hdl := next_one k l hka hl
    have full : ∀ a ∈ H i, 4 ≤ (C a).card := by
      intro a ha
      have hm : a = k ∨ a = l := by simpa [H, hk, hl] using ha
      rcases hm with h | h
      · subst a
        exact (four k hka hdk).ge
      · subst a
        exact (four l hla hdl).ge
    have hm := misses i 4 full
    have hc := four i hi hd
    have hh := hsingle i k hk
    have hb := small_ball i hi
    have he := internal (C i)
    have loc := local_count i
    rw [hc] at hb he loc
    omega

  -- The ten-arc capacity of A now forces internal outdegree exactly two.
  have dreg (i : V) (hi : i ∈ A) : (D i).card = 2 := by
    have hsize : (A.erase i).card = 4 := by rw [Finset.card_erase_of_mem hi, hA]
    have hrest : 8 ≤ ∑ a ∈ A.erase i, (D a).card := calc
      8 = ∑ _a ∈ A.erase i, (2 : ℕ) := by simp [hsize, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun a ha => dtwo a (Finset.mem_erase.mp ha).2
    have ht : (∑ a ∈ A.erase i, (D a).card) + (D i).card = E A A :=
      Finset.sum_erase_add A (fun a => (D a).card) hi
    have hp := dtwo i hi
    omega
  have wide (i : V) (hi : i ∈ A) : 4 ≤ (H i).card := by
    have hd := dreg i hi
    have eb := internal (D i)
    rw [hd] at eb
    have hex : ∃ a ∈ D i, (F a ∩ D i).card = 0 := by
      by_contra hn
      have vone (a : V) (ha : a ∈ D i) : 1 ≤ (F a ∩ D i).card := by
        have hne : (F a ∩ D i).card ≠ 0 := fun h => hn ⟨a, ha, h⟩
        omega
      have hle : (D i).card ≤ E (D i) (D i) := calc
        _ = ∑ _a ∈ D i, (1 : ℕ) := by simp
        _ ≤ ∑ a ∈ D i, (F a ∩ D i).card := Finset.sum_le_sum vone
        _ = _ := rfl
      omega
    obtain ⟨a, ha, he⟩ := hex
    have hdj : Disjoint (D i) (D a) := by
      apply Finset.disjoint_left.mpr
      intro z hz hza
      have hz' : z ∈ F a ∩ D i := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hza).1, hz⟩
      have hp : 0 < (F a ∩ D i).card := Finset.card_pos.mpr ⟨z, hz'⟩
      omega
    have hs : D i ∪ D a ⊆ H i := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, h⟩)
    have hh := Finset.card_le_card hs
    rw [Finset.card_union_of_disjoint hdj, hd, dreg a (ds i ha)] at hh
    exact hh
  have cge (i : V) (hi : i ∈ A) : 3 ≤ (C i).card := by
    have hp := parts i hi
    have hm : 5 ≤ (F i).card := hmin i
    have hd := dreg i hi
    omega
  have cfull (i : V) (hi : i ∈ A) : (C i).card = 4 := by
    by_contra hn
    have hc : (C i).card = 3 := by
      have h₁ := cge i hi
      have h₂ := cmax i
      omega
    have hm := misses i 3 (fun a ha => cge a (hsub i ha))
    have loc := local_count i
    have he := internal (C i)
    have hb := small_ball i hi
    have hd := dreg i hi
    have hw := wide i hi
    rw [hc] at loc he hb
    omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have hm := misses i 4 (fun a ha => (cfull a (hsub i ha)).ge)
  have loc := local_count i
  have he := internal (C i)
  have hb := small_ball i hi
  have hd := dreg i hi
  have hw := wide i hi
  have hc := cfull i hi
  rw [hc] at loc he hb
  omega
```
