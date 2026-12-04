```lean
theorem syn_teach {A Z : Type} (F : A → Z → Bool) (r : ℕ)
    (T : Finset A) (ht : T.Nonempty) (hn : T.card ≤ 2 ^ r) :
    ∃ t ∈ T, ∃ Q : Finset Z, Q.card ≤ r ∧
      ∀ u ∈ T, (∀ z ∈ Q, F t z = F u z) → F t = F u := by
  classical
  induction r generalizing T with
  | zero =>
    obtain ⟨a, ha⟩ := ht
    refine ⟨a, ha, ∅, by simp, ?_⟩
    intro u hu _
    have h1 : T.card ≤ 1 := by simpa using hn
    exact congrArg F (Finset.card_le_one.mp h1 a ha u hu)
  | succ r ih =>
    obtain ⟨a, ha⟩ := ht
    by_cases same : ∀ u ∈ T, F a = F u
    · exact ⟨a, ha, ∅, by simp, fun u hu _ => same u hu⟩
    push Not at same
    obtain ⟨v, hv, hav⟩ := same
    obtain ⟨z, hz⟩ : ∃ z, F a z ≠ F v z := by
      by_contra! h
      exact hav (funext h)
    let U := T.filter fun t => F t z = F a z
    let V := T.filter fun t => F t z ≠ F a z
    have hd : Disjoint U V := Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_filter.mp h').2 (Finset.mem_filter.mp h).2
    have huv : U ∪ V = T := by
      ext t
      by_cases h : F t z = F a z <;> simp [U, V, h]
    have hs := Finset.card_union_of_disjoint hd
    rw [huv] at hs
    rw [pow_succ] at hn
    obtain ⟨W, hw, hwcard, hwsub, hwtest⟩ :
        ∃ W : Finset A, W.Nonempty ∧ W.card ≤ 2 ^ r ∧ W ⊆ T ∧
          ∀ t ∈ W, ∀ u ∈ T, F t z = F u z → u ∈ W := by
      by_cases he : U.card ≤ V.card
      · refine ⟨U, ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩, by omega,
          Finset.filter_subset _ _, ?_⟩
        intro t ht u hu h
        exact Finset.mem_filter.mpr ⟨hu, h ▸ (Finset.mem_filter.mp ht).2⟩
      · refine ⟨V, ⟨v, Finset.mem_filter.mpr ⟨hv, Ne.symm hz⟩⟩, by omega,
          Finset.filter_subset _ _, ?_⟩
        intro t ht u hu h
        exact Finset.mem_filter.mpr ⟨hu, h ▸ (Finset.mem_filter.mp ht).2⟩
    obtain ⟨t, htw, Q, hq, htest⟩ := ih W hw hwcard
    refine ⟨t, hwsub htw, insert z Q, ?_, ?_⟩
    · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hq)
    · intro u hu huq
      apply htest u (hwtest t htw u hu (huq z (Finset.mem_insert_self _ _)))
      exact fun q h => huq q (Finset.mem_insert_of_mem h)

theorem syn_rank_budget {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    (g : G → Bool) (H : I → G) (r k : ℕ) (hr : Fintype.card G ≤ 2 ^ r)
    (cap : ∀ z, (Finset.univ.filter fun i => g (z + H i) ≠ g z).card ≤ k) :
    (Finset.univ.filter fun i => ∃ z, g (z + H i) ≠ g z).card ≤ r * k := by
  classical
  obtain ⟨t, _, Q, hQ, htest⟩ := syn_teach (fun t z : G => g (z + t)) r
    Finset.univ Finset.univ_nonempty (by simpa using hr)
  let S (q : G) := Finset.univ.filter fun i => g (q + t + H i) ≠ g (q + t)
  have hc : (Finset.univ.filter fun i => ∃ z, g (z + H i) ≠ g z) ⊆ Q.biUnion S := by
    intro i hi
    apply Finset.mem_biUnion.mpr
    by_contra! h
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hi).2
    have he := htest (t + H i) (Finset.mem_univ _) (by
      intro q hq
      have hh := h q hq
      simpa [S, add_assoc, eq_comm] using hh)
    have hh := congrFun he (z - t)
    exact hz (by simpa only [← add_assoc, sub_add_cancel] using hh.symm)
  calc
    _ ≤ (Q.biUnion S).card := Finset.card_le_card hc
    _ ≤ ∑ q ∈ Q, (S q).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, k := Finset.sum_le_sum fun q _ => cap (q + t)
    _ = Q.card * k := by simp
    _ ≤ r * k := Nat.mul_le_mul_right k hQ

theorem syn_private_budget {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    (g : G → Bool) (H : I → G) (r k : ℕ) (hr : Fintype.card G ≤ 2 ^ r)
    (cap : ∀ z, (Finset.univ.filter fun i => g (z + H i) ≠ g z).card ≤ k)
    (a : G) (J : Finset (Finset I))
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hs : ∀ B ∈ J, g (a + ∑ i ∈ B, H i) ≠ g a) :
    2 * J.card ≤ r * k + k := by
  classical
  let R := Finset.univ.filter fun i => ∃ z, g (z + H i) ≠ g z
  let D := Finset.univ.filter fun i => g (a + H i) ≠ g a
  have norm (B : Finset I) (z : G) :
      g (z + ∑ i ∈ B, H i) = g (z + ∑ i ∈ B ∩ R, H i) := by
    induction B using Finset.induction_on generalizing z with
    | empty => simp
    | @insert i B hi ih =>
      by_cases hir : i ∈ R
      · have he : insert i B ∩ R = insert i (B ∩ R) := by
          ext j
          by_cases h : j = i <;> simp [h, hir]
        have hi' : i ∉ B ∩ R := fun h => hi (Finset.mem_inter.mp h).1
        rw [he, Finset.sum_insert hi, Finset.sum_insert hi', ← add_assoc, ← add_assoc]
        exact ih (z + H i)
      · have he : insert i B ∩ R = B ∩ R := by
          ext j
          by_cases h : j = i <;> simp [h, hir]
        have hfix (w : G) : g (w + H i) = g w := by
          by_contra hn
          exact hir (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hn⟩)
        have hadd : z + (H i + ∑ j ∈ B, H j) = (z + ∑ j ∈ B, H j) + H i := by abel
        rw [he, Finset.sum_insert hi, hadd, hfix]
        exact ih z
  have htwo (B : Finset I) (hB : B ∈ J) : 2 ≤ (B ∩ R).card + (B ∩ D).card := by
    have hne := hs B hB
    rw [norm B a] at hne
    have hpos : (B ∩ R).Nonempty := by
      by_contra hn
      simp [Finset.not_nonempty_iff_eq_empty.mp hn] at hne
    obtain ⟨i, hi⟩ := hpos
    by_cases h2 : 2 ≤ (B ∩ R).card
    · omega
    · have h1 : (B ∩ R).card ≤ 1 := by omega
      have he : B ∩ R = {i} := by
        ext j
        constructor
        · intro hj
          exact Finset.mem_singleton.mpr (Finset.card_le_one.mp h1 j hj i hi)
        · intro hj
          rcases Finset.mem_singleton.mp hj with rfl
          exact hi
      have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [he] using hne⟩
      have hp := Finset.card_pos.mpr
        (show (B ∩ D).Nonempty from ⟨i, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hi).1, hiD⟩⟩)
      simpa [he] using (show 2 ≤ 1 + (B ∩ D).card by omega)
  have charge (A : Finset I) : ∑ B ∈ J, (B ∩ A).card ≤ A.card := by
    calc
      _ = (J.biUnion fun B => B ∩ A).card := by
        symm
        apply Finset.card_biUnion
        intro B hB C hC hne
        exact (hd B hB C hC hne).mono Finset.inter_subset_left Finset.inter_subset_left
      _ ≤ A.card := Finset.card_le_card (by
        intro i hi
        obtain ⟨B, _, hm⟩ := Finset.mem_biUnion.mp hi
        exact (Finset.mem_inter.mp hm).2)
  calc
    2 * J.card = ∑ _B ∈ J, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ B ∈ J, ((B ∩ R).card + (B ∩ D).card) := Finset.sum_le_sum htwo
    _ = (∑ B ∈ J, (B ∩ R).card) + ∑ B ∈ J, (B ∩ D).card := Finset.sum_add_distrib
    _ ≤ R.card + D.card := add_le_add (charge R) (charge D)
    _ ≤ r * k + k := add_le_add (syn_rank_budget g H r k hr cap) (cap a)

theorem syn_rank_five_exclusion {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    (g : G → Bool) (H : I → G) (hr : Fintype.card G ≤ 32)
    (cap : ∀ z, (Finset.univ.filter fun i => g (z + H i) ≠ g z).card ≤ 3)
    (a : G) (J : Finset (Finset I))
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hs : ∀ B ∈ J, g (a + ∑ i ∈ B, H i) ≠ g a) : J.card ≤ 9 := by
  have h := syn_private_budget g H 5 3 hr cap a J hd hs
  omega

noncomputable def syn_sum {G I : Type} [AddCommGroup G] [Fintype I]
    (H : I → G) (x : I → Bool) : G :=
  ∑ i, if x i then H i else 0

theorem syn_sum_flip {G I : Type} [AddCommGroup G] [Fintype I]
    (H : I → G) (hcol : ∀ i, H i + H i = 0) (x : I → Bool) (B : Finset I) :
    syn_sum H (flip x B) = syn_sum H x + ∑ i ∈ B, H i := by
  classical
  have he : (∑ i, if i ∈ B then H i else 0) = ∑ i ∈ B, H i := by
    rw [← Finset.sum_filter]
    simp
  unfold syn_sum
  rw [← he, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ B <;> cases hx : x i <;> simp [flip, hi, hx, hcol]

theorem syn_cube_budget {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
    (g : G → Bool) (H : I → G) (hcol : ∀ i, H i + H i = 0)
    (onto : Function.Surjective (syn_sum H)) (r k : ℕ) (hr : Fintype.card G ≤ 2 ^ r)
    (hsens : sensitivity (g ∘ syn_sum H) ≤ k) :
    blockSensitivity (g ∘ syn_sum H) ≤ (r * k + k) / 2 := by
  classical
  have cap (z : G) : (Finset.univ.filter fun i => g (z + H i) ≠ g z).card ≤ k := by
    obtain ⟨x, rfl⟩ := onto z
    have hh : sensitivityAt (g ∘ syn_sum H) x ≤ k :=
      (Finset.le_sup (f := sensitivityAt (g ∘ syn_sum H)) (Finset.mem_univ x)).trans hsens
    simpa only [sensitivityAt, Function.comp_apply, syn_sum_flip H hcol,
      Finset.sum_singleton] using hh
  unfold blockSensitivity
  apply Finset.sup_le
  intro x _
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro J _
  split_ifs with hj
  · have hh := syn_private_budget g H r k hr cap (syn_sum H x) J hj.1 (by
      intro B hB
      simpa only [Function.comp_apply, syn_sum_flip H hcol] using (hj.2 B hB).2)
    omega
  · exact Nat.zero_le _
```
