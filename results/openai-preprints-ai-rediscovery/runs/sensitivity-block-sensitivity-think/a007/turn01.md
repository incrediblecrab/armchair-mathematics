```lean
namespace GuardFace

def adds {I : Type} [Fintype I] [DecidableEq I]
    (v : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun i => v (insert i S) ≠ v S

def dels {I : Type} [DecidableEq I]
    (v : Finset I → Bool) (S : Finset I) : Finset I :=
  S.filter fun i => v (S.erase i) ≠ v S

private theorem two_le {I : Type} [DecidableEq I] {S : Finset I} {i j : I}
    (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) : 2 ≤ S.card := by
  have hsub : ({i, j} : Finset I) ⊆ S := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact hj
  simpa [hne] using Finset.card_le_card hsub

private theorem ins_union {I : Type} [DecidableEq I] (i : I) (S T : Finset I) :
    (insert i S) ∪ T = insert i (S ∪ T) := by
  ext j
  simp only [Finset.mem_union, Finset.mem_insert]
  tauto

/-- At the weighted search threshold `(L,q) = (3,2)`, isolate one blocking
coordinate as the Boolean argument and retain any unblocked coordinates as
`I`. On the blocked side, acceptance is either impossible or is exactly a
conjunction of one to three retained bits. No symmetry of the table is needed. -/
theorem single_guard_normal_form {I : Type} [Fintype I] [DecidableEq I]
    (f : Bool → Finset I → Bool)
    (budget : ∀ (b : Bool) (S : Finset I),
      (adds (f b) S).card + 2 * (dels (f b) S).card +
        (if f (!b) S ≠ f b S then (if b then 2 else 1) else 0) ≤
          (if f b S = true then 6 else 3))
    (hbase : f false ∅ = true)
    (hfree : ∀ i, f false {i} = true)
    (hguard : f true ∅ = false) :
    (∀ S, f false S = true) ∧
      ((∀ S, f true S = false) ∨
        ∃ R : Finset I, R.Nonempty ∧ R.card ≤ 3 ∧
          ∀ S, (f true S = true ↔ R ⊆ S)) := by
  classical
  have square (S : Finset I) (i j : I) (hi : i ∉ S) (hj : j ∉ S)
      (hne : i ≠ j) (pi : f false (insert i S) = true)
      (pj : f false (insert j S) = true) :
      f false (insert i (insert j S)) = true := by
    let V := insert i (insert j S)
    change f false V = true
    cases hv : f false V with
    | true => rfl
    | false =>
      have ei : V.erase i = insert j S := by
        apply Finset.erase_insert
        simp [hne, hi]
      have ej : V.erase j = insert i S := by
        change (insert i (insert j S)).erase j = insert i S
        rw [Finset.insert_comm i j S]
        apply Finset.erase_insert
        simp [Ne.symm hne, hj]
      have mi : i ∈ dels (f false) V :=
        Finset.mem_filter.mpr ⟨by simp [V], by simp [ei, pj, hv]⟩
      have mj : j ∈ dels (f false) V :=
        Finset.mem_filter.mpr ⟨by simp [V], by simp [ej, pi, hv]⟩
      have htwo := two_le mi mj hne
      have cap := budget false V
      simp [hv] at cap
      omega
  have low (S : Finset I) :
      f false S = true ∧ ∀ i, f false (insert i S) = true := by
    induction S using Finset.induction_on with
    | empty => exact ⟨hbase, by simpa using hfree⟩
    | @insert i S hi ih =>
      refine ⟨ih.2 i, ?_⟩
      intro j
      by_cases hj : j ∈ insert i S
      · simpa only [Finset.insert_eq_of_mem hj] using ih.2 i
      · have hn : j ≠ i ∧ j ∉ S := by
          simpa only [Finset.mem_insert, not_or] using hj
        exact square S j i hn.2 hi hn.1 (ih.2 j) (ih.2 i)
  refine ⟨fun S => (low S).1, ?_⟩
  have lock (S : Finset I) (hs : f true S = false) :
      (dels (f true) S).card = 0 ∧ (adds (f true) S).card ≤ 1 := by
    have cap := budget true S
    simp [hs, (low S).1] at cap
    constructor <;> omega
  have step (S : Finset I) (i : I) (hs : f true S = true) :
      f true (insert i S) = true := by
    by_cases hi : i ∈ S
    · simpa only [Finset.insert_eq_of_mem hi] using hs
    cases he : f true (insert i S) with
    | true => rfl
    | false =>
      have hm : i ∈ dels (f true) (insert i S) :=
        Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,
          by simp [Finset.erase_insert hi, hs, he]⟩
      have hp := Finset.card_pos.mpr
        (show (dels (f true) (insert i S)).Nonempty from ⟨i, hm⟩)
      have hz := (lock _ he).1
      omega
  have mono {S T : Finset I} (hst : S ⊆ T) (hs : f true S = true) :
      f true T = true := by
    have aux (B : Finset I) : f true (B ∪ S) = true := by
      induction B using Finset.induction_on with
      | empty => simpa using hs
      | @insert i B _ ih =>
        rw [ins_union]
        exact step _ _ ih
    have he : T ∪ S = T := by
      ext k
      simp only [Finset.mem_union]
      exact ⟨fun h => h.elim id (fun hk => hst hk), Or.inl⟩
    simpa only [he] using aux T
  by_cases has : ∃ T, f true T = true
  · right
    obtain ⟨T₀, ht₀⟩ := has
    let G := Finset.univ.filter fun T : Finset I => f true T = true
    have hG : G.Nonempty :=
      ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₀⟩⟩
    obtain ⟨R, hr, hmin⟩ :=
      Finset.exists_min_image G (fun T : Finset I => T.card) hG
    have hR : f true R = true := (Finset.mem_filter.mp hr).2
    have delR (i : I) (hi : i ∈ R) : f true (R.erase i) = false := by
      cases he : f true (R.erase i) with
      | false => rfl
      | true =>
        have hm : R.erase i ∈ G :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
        exact ((not_lt_of_ge (hmin _ hm)) (Finset.card_erase_lt_of_mem hi)).elim
    have hne : R ≠ ∅ := by
      intro he
      simp [he, hguard] at hR
    have hsub : R ⊆ dels (f true) R := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨hi, by simp [delR i hi, hR]⟩
    have hsize : R.card ≤ 3 := by
      have hc := Finset.card_le_card hsub
      have cap := budget true R
      simp [hR, (low R).1] at cap
      omega
    refine ⟨R, Finset.nonempty_iff_ne_empty.mpr hne, hsize, ?_⟩
    have misses (i : I) (hi : i ∈ R) (T : Finset I) :
        i ∉ T → f true (T ∪ R.erase i) = false := by
      induction T using Finset.induction_on with
      | empty =>
        intro _
        simpa using delR i hi
      | @insert j T _ ih =>
        intro hit
        have hni : i ≠ j ∧ i ∉ T := by
          simpa only [Finset.mem_insert, not_or] using hit
        let V := T ∪ R.erase i
        have hz : f true V = false := ih hni.2
        have hc : R ⊆ insert i V := by
          intro k hk
          by_cases e : k = i
          · exact Finset.mem_insert.mpr (Or.inl e)
          · exact Finset.mem_insert_of_mem
              (Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨e, hk⟩)))
        have hp := mono hc hR
        have mi : i ∈ adds (f true) V :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp, hz]⟩
        rw [ins_union]
        change f true (insert j V) = false
        cases he : f true (insert j V) with
        | false => rfl
        | true =>
          have mj : j ∈ adds (f true) V :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [he, hz]⟩
          have htwo := two_le mi mj hni.1
          have hone := (lock V hz).2
          omega
    intro S
    constructor
    · intro hs i hi
      by_contra hn
      have hz := misses i hi S hn
      have hu : S ⊆ S ∪ R.erase i :=
        fun _ hk => Finset.mem_union.mpr (Or.inl hk)
      have hp := mono hu hs
      simp [hz] at hp
    · intro h
      exact mono h hR
  · left
    intro S
    cases he : f true S with
    | false => rfl
    | true => exact (has ⟨S, he⟩).elim

end GuardFace
```
