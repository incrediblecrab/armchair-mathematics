```lean
namespace RadiusTwelve

def parents {I : Type} [DecidableEq I] (g : Finset I → Bool)
    (X : Finset I) (v : Bool) : Finset I :=
  X.filter fun i => g (X.erase i) = v

def deletionOK {I : Type} [DecidableEq I] (a b : ℕ)
    (g : Finset I → Bool) (X : Finset I) : Prop :=
  (parents g X (!(g X))).card ≤ if g X then b else a

private theorem split_count {I : Type} [DecidableEq I]
    (S : Finset I) (p : I → Bool) :
    (S.filter fun i => p i = false).card +
      (S.filter fun i => p i = true).card = S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    cases h : p i <;> simp [Finset.filter_insert, h, hi] <;> omega

set_option maxHeartbeats 1500000 in
private theorem parent_gap {I : Type} [DecidableEq I]
    (a b : ℕ) (g : Finset I → Bool) (X : Finset I)
    (big : a + b + a*b + 1 < X.card)
    (ok : ∀ i ∈ X, deletionOK a b g (X.erase i)) :
    (parents g X true).card ≤ a ∨ (parents g X false).card ≤ b := by
  classical
  let Y := parents g X true
  let N := parents g X false
  let e (i j : I) := g ((X.erase i).erase j)
  have ymem {i : I} (hi : i ∈ Y) : i ∈ X ∧ g (X.erase i) = true :=
    Finset.mem_filter.mp hi
  have nmem {j : I} (hj : j ∈ N) : j ∈ X ∧ g (X.erase j) = false :=
    Finset.mem_filter.mp hj
  have distinct {i j : I} (hi : i ∈ Y) (hj : j ∈ N) : i ≠ j := by
    rintro rfl
    have h := (nmem hj).2
    simp [(ymem hi).2] at h
  have row (i : I) (hi : i ∈ Y) :
      (N.filter fun j => e i j = false).card ≤ b := by
    have sub : (N.filter fun j => e i j = false) ⊆ parents g (X.erase i) false := by
      intro j hj
      obtain ⟨hn, he⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨(distinct hi hn).symm, (nmem hn).1⟩, he⟩
    exact (Finset.card_le_card sub).trans
      (by simpa [deletionOK, (ymem hi).2] using ok i (ymem hi).1)
  have col (j : I) (hj : j ∈ N) :
      (Y.filter fun i => e i j = true).card ≤ a := by
    have sub : (Y.filter fun i => e i j = true) ⊆ parents g (X.erase j) true := by
      intro i hi
      obtain ⟨hy, he⟩ := Finset.mem_filter.mp hi
      have swap : (X.erase i).erase j = (X.erase j).erase i := by
        ext t
        simp [and_left_comm]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨distinct hy hj, (ymem hy).1⟩,
          by simpa only [e, swap] using he⟩
    exact (Finset.card_le_card sub).trans
      (by simpa [deletionOK, (nmem hj).2] using ok j (nmem hj).1)
  have cross : Y.card * N.card ≤ Y.card * b + N.card * a := by
    calc
      Y.card * N.card = ∑ i ∈ Y,
          ((N.filter fun j => e i j = false).card +
           (N.filter fun j => e i j = true).card) := by
             simp [split_count]
      _ = (∑ i ∈ Y, (N.filter fun j => e i j = false).card) +
          (∑ i ∈ Y, (N.filter fun j => e i j = true).card) :=
            Finset.sum_add_distrib
      _ = (∑ i ∈ Y, (N.filter fun j => e i j = false).card) +
          (∑ j ∈ N, (Y.filter fun i => e i j = true).card) := by
            congr 1
            simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
            exact Finset.sum_comm
      _ ≤ (∑ _i ∈ Y, b) + (∑ _j ∈ N, a) :=
            Nat.add_le_add (Finset.sum_le_sum row) (Finset.sum_le_sum col)
      _ = _ := by simp
  have size : N.card + Y.card = X.card :=
    split_count X (fun i => g (X.erase i))
  change Y.card ≤ a ∨ N.card ≤ b
  by_contra! h
  obtain ⟨u, hu⟩ : ∃ u, Y.card = a + 1 + u :=
    ⟨Y.card - (a+1), by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, N.card = b + 1 + v :=
    ⟨N.card - (b+1), by omega⟩
  rw [hu, hv] at cross size
  nlinarith only [cross, size, big, Nat.zero_le (u*v)]

def fill {I : Type} [DecidableEq I] (a R : ℕ)
    (seed : Finset I → Bool) (k : ℕ) : Finset I → Bool :=
  Nat.rec seed (fun t g X =>
    if X.card ≤ R+t then g X else decide (a < (parents g X true).card)) k

private theorem deletion_seed_completion {I : Type} [Fintype I] [DecidableEq I]
    (a b R : ℕ) (seed : Finset I → Bool)
    (hR : a + b + a*b + 1 ≤ R)
    (hs : ∀ X, X.card ≤ R → deletionOK a b seed X) :
    (∀ X, X.card ≤ R → fill a R seed (Fintype.card I) X = seed X) ∧
    ∀ X, deletionOK a b (fill a R seed (Fintype.card I)) X := by
  have stages (k : ℕ) :
      (∀ X, X.card ≤ R → fill a R seed k X = seed X) ∧
      ∀ X, X.card ≤ R+k → deletionOK a b (fill a R seed k) X := by
    induction k with
    | zero => exact ⟨fun _ _ => rfl, hs⟩
    | succ k ih =>
      let g := fill a R seed k
      let g' := fill a R seed (k+1)
      have rule (X : Finset I) : g' X =
          if X.card ≤ R+k then g X else decide (a < (parents g X true).card) := rfl
      have old (X : Finset I) (hx : X.card ≤ R+k) : g' X = g X := by
        rw [rule, if_pos hx]
      refine ⟨fun X hx => (old X (by omega)).trans (ih.1 X hx), ?_⟩
      intro X hx
      change deletionOK a b g' X
      have small (i : I) (hi : i ∈ X) : (X.erase i).card ≤ R+k := by
        rw [Finset.card_erase_of_mem hi]
        omega
      have same (v : Bool) : parents g' X v = parents g X v := by
        unfold parents
        apply Finset.filter_congr
        intro i hi
        rw [old _ (small i hi)]
      unfold deletionOK
      rw [same]
      by_cases ho : X.card ≤ R+k
      · rw [old X ho]
        exact ih.2 X ho
      · have gap := parent_gap a b g X (by omega)
            (fun i hi => ih.2 _ (small i hi))
        rw [rule, if_neg ho]
        by_cases ha : (parents g X true).card ≤ a
        · simpa [Nat.not_lt_of_ge ha] using ha
        · simpa [lt_of_not_ge ha] using gap.resolve_left ha
  obtain ⟨agree, ok⟩ := stages (Fintype.card I)
  exact ⟨agree, fun X => ok X (by have := Finset.card_le_univ X; omega)⟩

def falls {I : Type} [DecidableEq I] (g : Finset I → Bool)
    (X : Finset I) : Finset I :=
  X.filter fun i => g (X.erase i) ≠ g X

structure MarkedStar {I : Type} [DecidableEq I] (g : Finset I → Bool)
    (X D U : Finset I) (c : Bool) : Prop where
  center : g X = c
  down_mem : D ⊆ X
  up_out : ∀ i ∈ U, i ∉ X
  down_val : ∀ i ∈ D, g (X.erase i) = !c
  up_val : ∀ i ∈ U, g (insert i X) = !c

private theorem stays {I : Type} [DecidableEq I] (g : Finset I → Bool)
    {X : Finset I} {j : I} (hj : j ∈ X) (hn : j ∉ falls g X) :
    g (X.erase j) = g X := by
  by_contra h
  exact hn (Finset.mem_filter.mpr ⟨hj, h⟩)

set_option maxHeartbeats 1500000 in
theorem localize_mixed_star {I : Type} [DecidableEq I]
    (cap : Bool → ℕ) (g : Finset I → Bool)
    (budget : ∀ X, (falls g X).card ≤ cap (g X))
    (X D U : Finset I) (c : Bool) (star : MarkedStar g X D U c) :
    ∃ Y ⊆ X,
      Y.card ≤ cap c + D.card * cap (!c) + U.card * (cap (!c) - 1) ∧
      MarkedStar g Y D U c := by
  classical
  let K := cap c + D.card * cap (!c) + U.card * (cap (!c) - 1)
  suffices aux : ∀ n : ℕ, ∀ Z : Finset I, Z.card = n → MarkedStar g Z D U c →
      ∃ Y ⊆ Z, Y.card ≤ K ∧ MarkedStar g Y D U c from
    aux _ X rfl star
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Z hn s
    by_cases small : Z.card ≤ K
    · exact ⟨Z, fun _ ht => ht, small, s⟩
    let A := falls g Z
    let B := D.biUnion fun i => falls g (Z.erase i)
    let E := U.biUnion fun i => (falls g (insert i Z)).erase i
    have ha : A.card ≤ cap c := by simpa only [s.center] using budget Z
    have hb : B.card ≤ D.card * cap (!c) := by
      calc
        B.card ≤ ∑ i ∈ D, (falls g (Z.erase i)).card := by
          apply Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ D, cap (!c) := by
          apply Finset.sum_le_sum
          intro i hi
          simpa only [s.down_val i hi] using budget (Z.erase i)
        _ = _ := by simp
    have he : E.card ≤ U.card * (cap (!c) - 1) := by
      calc
        E.card ≤ ∑ i ∈ U, ((falls g (insert i Z)).erase i).card := by
          apply Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ U, (cap (!c) - 1) := by
          apply Finset.sum_le_sum
          intro i hi
          have hm : i ∈ falls g (insert i Z) := by
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_insert_self _ _, ?_⟩
            rw [Finset.erase_insert (s.up_out i hi), s.center, s.up_val i hi]
            cases c <;> decide
          rw [Finset.card_erase_of_mem hm]
          exact Nat.sub_le_sub_right
            (by simpa only [s.up_val i hi] using budget (insert i Z)) 1
        _ = _ := by simp
    obtain ⟨j, hj, hjfree⟩ : ∃ j ∈ Z, j ∉ (A ∪ B) ∪ E := by
      by_contra! hall
      have hsub : Z ⊆ (A ∪ B) ∪ E := hall
      have h₁ := Finset.card_le_card hsub
      have h₂ := Finset.card_union_le (A ∪ B) E
      have h₃ := Finset.card_union_le A B
      dsimp only [K] at small
      omega
    simp only [Finset.mem_union, not_or] at hjfree
    have hstay : g (Z.erase j) = g Z := stays g hj hjfree.1.1
    have dij {i : I} (hi : i ∈ D) : i ≠ j := by
      intro eq
      have bad := s.down_val i hi
      rw [eq, hstay, s.center] at bad
      cases c <;> contradiction
    have shifted : MarkedStar g (Z.erase j) D U c := by
      refine ⟨hstay.trans s.center,
        fun i hi => Finset.mem_erase.mpr ⟨dij hi, s.down_mem hi⟩,
        fun i hi hm => s.up_out i hi (Finset.mem_of_mem_erase hm), ?_, ?_⟩
      · intro i hi
        have hnf : j ∉ falls g (Z.erase i) :=
          fun hf => hjfree.1.2 (Finset.mem_biUnion.mpr ⟨i, hi, hf⟩)
        have hji : j ∈ Z.erase i := Finset.mem_erase.mpr ⟨(dij hi).symm, hj⟩
        have swap : (Z.erase j).erase i = (Z.erase i).erase j := by
          ext t
          simp [and_left_comm]
        rw [swap, stays g hji hnf, s.down_val i hi]
      · intro i hi
        have hji : j ≠ i := fun eq => s.up_out i hi (eq ▸ hj)
        have hnf : j ∉ falls g (insert i Z) :=
          fun hf => hjfree.2 (Finset.mem_biUnion.mpr
            ⟨i, hi, Finset.mem_erase.mpr ⟨hji, hf⟩⟩)
        have hmem : j ∈ insert i Z := Finset.mem_insert_of_mem hj
        have swap : insert i (Z.erase j) = (insert i Z).erase j := by
          ext t
          simp only [Finset.mem_insert, Finset.mem_erase]
          grind
        rw [swap, stays g hmem hnf, s.up_val i hi]
    have lt : (Z.erase j).card < n := by
      rw [Finset.card_erase_of_mem hj, ← hn]
      have hp := Finset.card_pos.mpr ⟨j, hj⟩
      omega
    obtain ⟨Y, hY, hsize, hstar⟩ := ih _ lt (Z.erase j) rfl shifted
    exact ⟨Y, fun _ ht => Finset.mem_of_mem_erase (hY ht), hsize, hstar⟩

def delCap (c : Bool) : ℕ := if c then 3 else 2
def costCap (c : Bool) : ℕ := if c then 9 else 6

theorem radius_ten_test {I : Type} [DecidableEq I] (g : Finset I → Bool)
    (budget : ∀ X, (falls g X).card ≤ delCap (g X))
    (near : ∀ (X D U : Finset I) (c : Bool), X.card ≤ 10 →
      MarkedStar g X D U c → 3 * D.card + 2 * U.card ≤ costCap c) :
    ∀ (X D U : Finset I) (c : Bool), MarkedStar g X D U c →
      3 * D.card + 2 * U.card ≤ costCap c := by
  classical
  intro X D U c s
  by_contra! bad
  have sub : D ⊆ falls g X := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨s.down_mem hi, ?_⟩
    rw [s.down_val i hi, s.center]
    cases c <;> decide
  have hd : D.card ≤ delCap c :=
    (Finset.card_le_card sub).trans (by simpa only [s.center] using budget X)
  have hlim : 3 * D.card ≤ costCap c := by
    cases c <;> simp [delCap, costCap] at hd ⊢ <;> omega
  let p := (costCap c - 3 * D.card) / 2 + 1
  have hp : p ≤ U.card := by dsimp only [p]; omega
  obtain ⟨V, hVU, hv⟩ := Finset.exists_subset_card_eq hp
  have sv : MarkedStar g X D V c :=
    ⟨s.center, s.down_mem, fun i hi => s.up_out i (hVU hi),
      s.down_val, fun i hi => s.up_val i (hVU hi)⟩
  obtain ⟨Y, _, hY, sy⟩ := localize_mixed_star delCap g budget X D V c sv
  have ten : delCap c + D.card * delCap (!c) + V.card * (delCap (!c) - 1) ≤ 10 := by
    rw [hv]
    dsimp only [p]
    cases c <;> simp [delCap, costCap] at hd ⊢ <;> omega
  have cost := near Y D V c (hY.trans ten) sy
  rw [hv] at cost
  dsimp only [p] at cost
  omega

/-- At `(L,q) = (3,3/2)`, a labeling of the radius-twelve ball extends
by an explicit rule if all marked stars contained in the ball obey the
weighted budget. No values of `seed` outside the ball are constrained. -/
theorem radius_twelve_extension {I : Type} [Fintype I] [DecidableEq I]
    (seed : Finset I → Bool)
    (near : ∀ (X D U : Finset I) (c : Bool), X.card ≤ 12 →
      (∀ i ∈ U, (insert i X).card ≤ 12) →
      MarkedStar seed X D U c → 3 * D.card + 2 * U.card ≤ costCap c) :
    let g := fill 2 12 seed (Fintype.card I)
    (∀ X, X.card ≤ 12 → g X = seed X) ∧
    ∀ (X D U : Finset I) (c : Bool), MarkedStar g X D U c →
      3 * D.card + 2 * U.card ≤ costCap c := by
  let g := fill 2 12 seed (Fintype.card I)
  have arith (c : Bool) (k : ℕ) (h : 3*k ≤ costCap c) : k ≤ delCap c := by
    cases c <;> simp [costCap, delCap] at h ⊢ <;> omega
  have hs (X : Finset I) (hx : X.card ≤ 12) : deletionOK 2 3 seed X := by
    let D := parents seed X (!(seed X))
    have st : MarkedStar seed X D ∅ (seed X) :=
      ⟨rfl, fun _ hi => (Finset.mem_filter.mp hi).1, by simp,
        fun _ hi => (Finset.mem_filter.mp hi).2, by simp⟩
    apply arith (seed X) D.card
    simpa using near X D ∅ (seed X) hx (by simp) st
  obtain ⟨agree, ok⟩ := deletion_seed_completion 2 3 12 seed (by decide) hs
  refine ⟨agree, radius_ten_test g ?_ ?_⟩
  · intro X
    have eq : falls g X = parents g X (!(g X)) := by
      ext i
      simp only [falls, parents, Finset.mem_filter]
      cases g (X.erase i) <;> cases g X <;> simp
    rw [eq]
    exact ok X
  · intro X D U c hx st
    have hx' : X.card ≤ 12 := by omega
    have hup (i : I) (hi : i ∈ U) : (insert i X).card ≤ 12 := by
      simpa [st.up_out i hi] using (show X.card + 1 ≤ 12 by omega)
    apply near X D U c hx' hup
    refine ⟨(agree X hx').symm.trans st.center, st.down_mem, st.up_out, ?_, ?_⟩
    · intro i hi
      have hd : (X.erase i).card ≤ 12 := by
        rw [Finset.card_erase_of_mem (st.down_mem hi)]
        omega
      exact (agree _ hd).symm.trans (st.down_val i hi)
    · intro i hi
      exact (agree _ (hup i hi)).symm.trans (st.up_val i hi)

end RadiusTwelve
```
