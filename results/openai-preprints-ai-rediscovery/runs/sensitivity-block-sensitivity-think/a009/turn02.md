```lean
set_option maxHeartbeats 1500000 in
/-- Two forbidden extensions through `u` force a double exchange below `A`. -/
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

set_option maxHeartbeats 1500000 in
/-- If the bottom two layers of a face reject exactly one pair, the whole
face rejects precisely the supersets of that pair. The pair need not lie
in `T`: the same statement then propagates an entirely accepting face. -/
theorem forbidden_pair_determines_face {I : Type} [Fintype I] [DecidableEq I]
    (g : Finset I → Bool)
    (budget : ∀ X : Finset I,
      2 * ((Finset.univ \ X).filter (fun k => g (insert k X) ≠ g X)).card +
      3 * (X.filter (fun k => g (X.erase k) ≠ g X)).card ≤
        (if g X then 9 else 6))
    (A T : Finset I) (hAT : Disjoint A T) (u v : I) (huv : u ≠ v)
    (small : ∀ S ⊆ T, S.card ≤ 2 →
      (g (A ∪ S) = false ↔ u ∈ S ∧ v ∈ S)) :
    ∀ S ⊆ T, g (A ∪ S) = false ↔ u ∈ S ∧ v ∈ S := by
  classical
  let up (Y : Finset I) := (Finset.univ \ Y).filter (fun k => g (insert k Y) ≠ g Y)
  let down (Y : Finset I) := Y.filter (fun k => g (Y.erase k) ≠ g Y)
  have cap (Y : Finset I) (hz : g Y = false) :
      2 * (up Y).card + 3 * (down Y).card ≤ 6 := by
    have H : 2 * (up Y).card + 3 * (down Y).card ≤ (if g Y then 9 else 6) := budget Y
    simpa only [hz, Bool.false_eq_true, if_false] using H
  have erase_union (D : Finset I) (hD : D ⊆ T) (a : I) (ha : a ∈ D) :
      (A ∪ D).erase a = A ∪ D.erase a := by
    have hn : a ∉ A := fun h => Finset.disjoint_left.mp hAT h (hD ha)
    ext z
    simp only [Finset.mem_erase, Finset.mem_union]
    grind
  suffices H : ∀ m : ℕ, ∀ S ⊆ T, S.card = m →
      (g (A ∪ S) = false ↔ u ∈ S ∧ v ∈ S) from fun S hS => H _ S hS rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hS hm
    by_cases hs : S.card ≤ 2
    · exact small S hS hs
    have recur (D : Finset I) (hd : D ⊆ S) (hc : D.card < S.card) :=
      ih D.card (by omega) D (hd.trans hS) rfl
    have smaller (k : I) (hk : k ∈ S) : (S.erase k).card < S.card := by
      rw [Finset.card_erase_of_mem hk]
      omega
    constructor
    · intro hz
      by_contra hn
      have sub : S ⊆ down (A ∪ S) := by
        intro k hk
        have hd := Finset.erase_subset k S
        have H := recur (S.erase k) hd (smaller k hk)
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_right A hk, ?_⟩
        rw [erase_union S hS k hk, hz]
        exact fun e => hn ⟨hd (H.mp e).1, hd (H.mp e).2⟩
      have hc := Finset.card_le_card sub
      have hb := cap _ hz
      omega
    · rintro ⟨hus, hvs⟩
      have ex : ∃ k ∈ S, k ≠ u ∧ k ≠ v := by
        by_contra he
        have sub : S ⊆ ({u, v} : Finset I) := by
          intro a ha
          by_contra hn
          exact he ⟨a, ha, (fun e => hn (by simp [e])), (fun e => hn (by simp [e]))⟩
        have hc := Finset.card_le_card sub
        have ht : ({u, v} : Finset I).card = 2 := by simp [huv]
        omega
      obtain ⟨k, hk, hku, hkv⟩ := ex
      let R := S.erase k
      have hRS : R ⊆ S := Finset.erase_subset _ _
      have hRT := hRS.trans hS
      have hlt : R.card < S.card := smaller k hk
      have hur : u ∈ R := Finset.mem_erase.mpr ⟨hku.symm, hus⟩
      have hvr : v ∈ R := Finset.mem_erase.mpr ⟨hkv.symm, hvs⟩
      have hz := (recur R hRS hlt).mpr ⟨hur, hvr⟩
      have del (a : I) (ha : a ∈ R) (he : a = u ∨ a = v) : a ∈ down (A ∪ R) := by
        have hd := Finset.erase_subset a R
        have H := recur (R.erase a) (hd.trans hRS) (lt_of_le_of_lt (Finset.card_le_card hd) hlt)
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_right A ha, ?_⟩
        rw [erase_union R hRT a ha, hz]
        intro hf
        obtain ⟨hu', hv'⟩ := H.mp hf
        rcases he with rfl | rfl
        · exact (Finset.mem_erase.mp hu').1 rfl
        · exact (Finset.mem_erase.mp hv').1 rfl
      have sub : ({u, v} : Finset I) ⊆ down (A ∪ R) := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact del _ hur (Or.inl rfl)
        · exact del _ hvr (Or.inr rfl)
      have hc := Finset.card_le_card sub
      have ht : ({u, v} : Finset I).card = 2 := by simp [huv]
      have hb := cap _ hz
      cases he : g (A ∪ S) with
      | false => rfl
      | true =>
        exfalso
        have hka : k ∉ A := fun h => Finset.disjoint_left.mp hAT h (hS hk)
        have nk : k ∉ A ∪ R := by simp [R, hka]
        have ins : insert k (A ∪ R) = A ∪ S := by
          ext z
          simp only [R, Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
          grind
        have hm' : k ∈ up (A ∪ R) := by
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, nk⟩,
            by simp [ins, he, hz]⟩
        have hp : 0 < (up (A ∪ R)).card := Finset.card_pos.mpr ⟨k, hm'⟩
        omega
```
