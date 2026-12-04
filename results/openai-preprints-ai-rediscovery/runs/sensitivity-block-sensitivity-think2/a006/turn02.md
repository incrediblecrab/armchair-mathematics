```lean
namespace RadialSearch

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
  | h n ih =>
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

/-- At `(L,q) = (3,3/2)`, once deletion budgets hold globally, every
mixed-budget violation has a witness centered within radius ten. The
upward leaves of such a witness are therefore within radius eleven. -/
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

end RadialSearch
```
