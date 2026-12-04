```lean
/-- At weighted budget `(3, 3/2)`, two forbidden pair extensions through `u`
force every double exchange below `A` whose two single deletions reject.
In particular, for a minimal accepting pair `A`, they force `{u}` to accept:
the forbidden-pair graph on rejecting singleton coordinates is a matching. -/
set_option maxHeartbeats 1500000 in
theorem forbidden_fan_double_exchange {I : Type} [Fintype I] [DecidableEq I]
    (g : Finset I → Bool)
    (budget : ∀ X : Finset I,
      2 * ((Finset.univ \ X).filter (fun k => g (insert k X) ≠ g X)).card +
      3 * (X.filter (fun k => g (X.erase k) ≠ g X)).card ≤
        (if g X then 9 else 6))
    (A N : Finset I) (u i j : I)
    (hu : u ∉ A) (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j)
    (hi0 : g (A.erase i) = false) (hj0 : g (A.erase j) = false)
    (hAu : g (insert u A) = true) (hsize : 2 ≤ N.card)
    (hN : ∀ v ∈ N, v ∉ insert u A ∧ g (insert v A) = true ∧
      g (insert v (insert u A)) = false) :
    g (insert u ((A.erase i).erase j)) = true := by
  classical
  let up (Y : Finset I) := (Finset.univ \ Y).filter (fun k => g (insert k Y) ≠ g Y)
  let down (Y : Finset I) := Y.filter (fun k => g (Y.erase k) ≠ g Y)
  have cap (Y : Finset I) :
      2 * (up Y).card + 3 * (down Y).card ≤ (if g Y then 9 else 6) := budget Y
  have trim (T : Finset I) {r k : I} (h : r ≠ k) :
      (insert r T).erase k = insert r (T.erase k) := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_insert]
    grind
  have one (Y : Finset I) (hY : g Y = true)
      (guards : ∀ v ∈ N, v ∉ Y ∧ g (insert v Y) = false) :
      (down Y).card ≤ 1 := by
    have sub : N ⊆ up Y := by
      intro v hv
      obtain ⟨hout, hz⟩ := guards v hv
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hout⟩, by simp [hz, hY]⟩
    have hc := Finset.card_le_card sub
    have hb := cap Y
    simp [hY] at hb
    omega
  have other (Y : Finset I) (k l : I) (hk : k ∈ Y) (hl : l ∈ Y)
      (hne : k ≠ l) (hY : g Y = true) (hd : (down Y).card ≤ 1)
      (hk0 : g (Y.erase k) = false) : g (Y.erase l) = true := by
    cases he : g (Y.erase l) with
    | true => rfl
    | false =>
      exfalso
      have sub : ({k, l} : Finset I) ⊆ down Y := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with ht | ht <;> subst t
        · exact Finset.mem_filter.mpr ⟨hk, by simp [hk0, hY]⟩
        · exact Finset.mem_filter.mpr ⟨hl, by simp [he, hY]⟩
      have hc := Finset.card_le_card sub
      have htwo : ({k, l} : Finset I).card = 2 := by simp [hne]
      omega
  have uk (k : I) (hk : k ∈ A) : u ≠ k := by
    rintro rfl
    exact hu hk
  -- At the forbidden extension, deleting either external coordinate accepts.
  -- A third accepting deletion would exceed the rejecting budget.
  have persist (k : I) (hk : k ∈ A) (v : I) (hv : v ∈ N) :
      g (insert v (insert u (A.erase k))) = false := by
    obtain ⟨hout, hvA, hX⟩ := hN v hv
    have hvu : v ≠ u := by
      rintro rfl
      exact hout (Finset.mem_insert_self _ _)
    have hvk : v ≠ k := by
      rintro rfl
      exact hout (Finset.mem_insert_of_mem hk)
    let X := insert v (insert u A)
    have ev : X.erase v = insert u A := by simp [X, hout]
    have eu : X.erase u = insert v A := by
      change (insert v (insert u A)).erase u = _
      rw [trim _ hvu]
      simp [hu]
    have ek : X.erase k = insert v (insert u (A.erase k)) := by
      change (insert v (insert u A)).erase k = _
      rw [trim _ hvk, trim _ (uk k hk)]
    change g X = false at hX
    cases he : g (insert v (insert u (A.erase k))) with
    | false => rfl
    | true =>
      exfalso
      have sub : ({v, u, k} : Finset I) ⊆ down X := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with ht | ht | ht <;> subst t
        · exact Finset.mem_filter.mpr ⟨by simp [X], by simp [ev, hAu, hX]⟩
        · exact Finset.mem_filter.mpr ⟨by simp [X], by simp [eu, hvA, hX]⟩
        · exact Finset.mem_filter.mpr ⟨by simp [X, hk], by simp [ek, he, hX]⟩
      have hc := Finset.card_le_card sub
      have hthree : ({v, u, k} : Finset I).card = 3 := by simp [hvu, hvk, uk k hk]
      have hb := cap X
      simp [hX] at hb
      omega
  have second (k l : I) (hk : k ∈ A) (hl : l ∈ A) (hne : k ≠ l)
      (hk0 : g (A.erase k) = false) (hfirst : g (insert u (A.erase k)) = true) :
      g (insert u ((A.erase k).erase l)) = true := by
    let Y := insert u (A.erase k)
    have guards : ∀ v ∈ N, v ∉ Y ∧ g (insert v Y) = false := by
      intro v hv
      refine ⟨?_, persist k hk v hv⟩
      intro hm
      apply (hN v hv).1
      rcases Finset.mem_insert.mp hm with e | e
      · simp [e]
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mp e).2
    have hout : u ∉ A.erase k := fun h => hu (Finset.mem_erase.mp h).2
    have hz : g (Y.erase u) = false := by simpa [Y, hout] using hk0
    have hlY : l ∈ Y := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hl⟩)
    have H := other Y u l (Finset.mem_insert_self _ _) hlY (uk l hl) hfirst
      (one Y hfirst guards) hz
    simpa only [Y, trim (A.erase k) (uk l hl)] using H
  by_cases hfirst : g (insert u (A.erase i)) = true
  · exact second i j hi hj hij hi0 hfirst
  · have hz : g (insert u (A.erase i)) = false := by
      cases h : g (insert u (A.erase i)) <;> simp_all
    have hd := one (insert u A) hAu (fun v hv => ⟨(hN v hv).1, (hN v hv).2.2⟩)
    have H := other (insert u A) i j (Finset.mem_insert_of_mem hi)
      (Finset.mem_insert_of_mem hj) hij hAu hd (by rwa [trim A (uk i hi)])
    rw [trim A (uk j hj)] at H
    have comm : (A.erase j).erase i = (A.erase i).erase j := by
      ext t
      simp only [Finset.mem_erase]
      tauto
    simpa only [comm] using second j i hj hi hij.symm hj0 H
```
