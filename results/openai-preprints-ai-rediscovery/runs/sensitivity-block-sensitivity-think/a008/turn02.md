```lean
/-- If all accepting sets have size at least `t`, two sensitive deletions at
a rejecting set are not enough to break monotonicity: it suffices that `t`
sensitive deletions at an accepting set forbid any sensitive addition.
In particular this applies at `(L,q) = (3,3/2)` on any zero-based
restriction with no accepting singleton or pair, taking `t = 3`. -/
theorem two_deletions_force_monotone {I : Type} [DecidableEq I]
    (g : Finset I → Bool) (U : Finset I) (t : ℕ)
    (hmin : ∀ A ⊆ U, g A = true → t ≤ A.card)
    (hreject : ∀ A ⊆ U, g A = false →
      (A.filter fun i => g (A.erase i) = true).card ≤ 2)
    (hsat : ∀ A ⊆ U, g A = true →
      t ≤ (A.filter fun i => g (A.erase i) = false).card →
      ∀ i ∈ U, g (insert i A) = true)
    (X Y : Finset I) (hXY : X ⊆ Y) (hYU : Y ⊆ U)
    (hX : g X = true) : g Y = true := by
  classical
  have erase_lt {V : Finset I} {i : I} (hi : i ∈ V) :
      (V.erase i).card < V.card := by
    rw [Finset.card_erase_of_mem hi]
    have := Finset.card_pos.mpr (show V.Nonempty from ⟨i, hi⟩)
    omega
  have away {A B : Finset I} {i : I} (h : A ⊆ B) (hn : i ∉ A) :
      A ⊆ B.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hj), h hj⟩
  have miss {A B : Finset I} (h : A ⊆ B) (hne : A ≠ B) :
      ∃ i ∈ B, i ∉ A := by
    by_contra! h'
    exact hne (Finset.ext fun i => ⟨fun hi => h hi, fun hi => h' i hi⟩)
  cases hy : g Y with
  | true => rfl
  | false =>
    exfalso
    let Bad (n : ℕ) := ∃ S : Finset I, S ⊆ U ∧ S.card = n ∧
      g S = false ∧ ∃ B ⊆ S, g B = true
    have hex : ∃ n, Bad n := ⟨Y.card, Y, hYU, rfl, hy, X, hXY, hX⟩
    obtain ⟨S, hSU, hsize, hf, B, hBS, ht⟩ := Nat.find_spec hex
    have pred (i : I) (hi : i ∈ S) (C : Finset I) (hC : C ⊆ S.erase i)
        (hc : g C = true) : g (S.erase i) = true := by
      cases he : g (S.erase i) with
      | true => rfl
      | false =>
        have hw : Bad (S.erase i).card :=
          ⟨_, (Finset.erase_subset _ _).trans hSU, rfl, he, C, hC, hc⟩
        have := Nat.find_min' hex hw
        have := erase_lt hi
        omega
    let Pos (n : ℕ) := ∃ A : Finset I, A ⊆ S ∧ A.card = n ∧ g A = true
    have hex' : ∃ n, Pos n := ⟨B.card, B, hBS, rfl, ht⟩
    obtain ⟨A, hAS, hsize', ha⟩ := Nat.find_spec hex'
    have hdel (j : I) (hj : j ∈ A) : g (A.erase j) = false := by
      cases he : g (A.erase j) with
      | false => rfl
      | true =>
        have hw : Pos (A.erase j).card :=
          ⟨_, (Finset.erase_subset _ _).trans hAS, rfl, he⟩
        have := Nat.find_min' hex' hw
        have := erase_lt hj
        omega
    have hAU := hAS.trans hSU
    have hat := hmin A hAU ha
    obtain ⟨i, hi, hiA⟩ := miss hAS (by rintro rfl; simp [ha] at hf)
    have hAi : A ⊆ S.erase i := away hAS hiA
    have hoi := pred i hi A hAi ha
    by_cases heq : A = S.erase i
    · have hsub : A ⊆ (A.filter fun j => g (A.erase j) = false) :=
        fun j hj => Finset.mem_filter.mpr ⟨hj, hdel j hj⟩
      have hk := hsat A hAU ha (hat.trans (Finset.card_le_card hsub)) i (hSU hi)
      rw [heq, Finset.insert_erase hi, hf] at hk
      contradiction
    obtain ⟨k, hk, hkA⟩ := miss hAi heq
    have hki := (Finset.mem_erase.mp hk).1
    have hks := (Finset.mem_erase.mp hk).2
    have hok := pred k hks A (away hAS hkA) ha
    let D := S.filter fun j => g (S.erase j) = true
    have hd : D.card ≤ 2 := hreject S hSU hf
    have hiD : i ∈ D := Finset.mem_filter.mpr ⟨hi, hoi⟩
    have hkD : k ∈ D := Finset.mem_filter.mpr ⟨hks, hok⟩
    have hsub : A ⊆ ((S.erase i).filter fun j =>
        g ((S.erase i).erase j) = false) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨hAi hj, ?_⟩
      cases he : g ((S.erase i).erase j) with
      | false => rfl
      | true =>
        have hss : (S.erase i).erase j ⊆ S.erase j := by
          intro v hv
          obtain ⟨hvj, hv'⟩ := Finset.mem_erase.mp hv
          exact Finset.mem_erase.mpr ⟨hvj, (Finset.mem_erase.mp hv').2⟩
        have hjD : j ∈ D := Finset.mem_filter.mpr ⟨hAS hj,
          pred j (hAS hj) _ hss he⟩
        have h3 : ({j, k, i} : Finset I) ⊆ D := by
          simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
            using And.intro hjD (And.intro hkD hiD)
        have hji : j ≠ i := fun e => hiA (e ▸ hj)
        have hjk : j ≠ k := fun e => hkA (e ▸ hj)
        have hbad := (Finset.card_le_card h3).trans hd
        simp [hji, hjk, hki] at hbad
    have hk' := hsat (S.erase i) ((Finset.erase_subset _ _).trans hSU) hoi
      (hat.trans (Finset.card_le_card hsub)) i (hSU hi)
    rw [Finset.insert_erase hi, hf] at hk'
    contradiction
```
