```lean
namespace GuardPrincipal

variable {I : Type} [DecidableEq I] {F : Finset I → Prop}

def RejectBudget (F : Finset I → Prop) : Prop :=
  ∀ A U D : Finset I, ¬ F A →
    (∀ i ∈ U, i ∉ A ∧ F (insert i A)) →
    (∀ i ∈ D, i ∈ A ∧ F (A.erase i)) →
    U.card + 2 * D.card ≤ 3

private theorem join_square (cap : RejectBudget F) (A : Finset I)
    {i j : I} (ne : i ≠ j) (fi : F (insert i A)) (fj : F (insert j A)) :
    F (insert i (insert j A)) := by
  classical
  by_cases hi : i ∈ A
  · have h : i ∈ insert j A := Finset.mem_insert_of_mem hi
    simpa only [Finset.insert_eq_of_mem h] using fj
  by_cases hj : j ∈ A
  · simpa only [Finset.insert_eq_of_mem hj] using fi
  by_contra hn
  have ei : (insert i (insert j A)).erase i = insert j A :=
    Finset.erase_insert (by simp [ne, hi])
  have ej : (insert i (insert j A)).erase j = insert i A := by
    rw [Finset.insert_comm i j]
    exact Finset.erase_insert (by simp [ne.symm, hj])
  have cost := cap (insert i (insert j A)) ∅ {i,j} hn (by simp) (by
    intro k hk
    rcases Finset.mem_insert.mp hk with h | h
    · subst k
      exact ⟨by simp, by rwa [ei]⟩
    · have e := Finset.mem_singleton.mp h
      subst k
      exact ⟨by simp, by rwa [ej]⟩)
  simp [ne] at cost

private theorem fill (cap : RejectBudget F) (D X : Finset I)
    (base : F X) (ones : ∀ i ∈ D, F (insert i X)) : F (D ∪ X) := by
  classical
  induction D using Finset.induction_on generalizing X with
  | empty => simpa using base
  | @insert i D hi ih =>
    have e : insert i D ∪ X = D ∪ insert i X := by
      ext k
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [e]
    apply ih (insert i X) (ones i (Finset.mem_insert_self _ _))
    intro j hj
    exact join_square cap X (fun h => hi (h ▸ hj))
      (ones j (Finset.mem_insert_of_mem hj)) (ones i (Finset.mem_insert_self _ _))

theorem spoiled_slice_is_principal (cap : RejectBudget F)
    (X K : Finset I) (b : I) (sep : Disjoint X K)
    (bx : b ∉ X) (bk : b ∉ K) (fx : F X) (spoiled : ¬ F (insert b X))
    (clean : ∀ i ∈ K, F (insert i X)) :
    (∀ D ⊆ K, ¬ F (insert b (D ∪ X))) ∨
      ∃ R ⊆ K, R.Nonempty ∧
        ∀ D ⊆ K, (F (insert b (D ∪ X)) ↔ R ⊆ D) := by
  classical
  let V (D : Finset I) := insert b (D ∪ X)
  let G (D : Finset I) := F (V D)
  have lower (D : Finset I) (dk : D ⊆ K) : F (D ∪ X) :=
    fill cap D X fx (fun i hi => clean i (dk hi))
  have lift {D E : Finset I} (de : D ⊆ E) (ek : E ⊆ K) (gd : G D) : G E := by
    have neighbors (i : I) (hi : i ∈ E) : F (insert i (V D)) := by
      have sub : insert i D ⊆ K := by
        intro k hk
        rcases Finset.mem_insert.mp hk with h | h
        · subst k
          exact ek hi
        · exact ek (de h)
      have e : insert i (D ∪ X) = insert i D ∪ X := by
        ext k
        simp only [Finset.mem_insert, Finset.mem_union]
        tauto
      apply join_square cap (D ∪ X) (i := i) (j := b)
      · intro h
        exact bk (h ▸ ek hi)
      · rw [e]
        exact lower _ sub
      · exact gd
    have h := fill cap E (V D) gd neighbors
    have e : E ∪ V D = V E := by
      ext k
      have sub : k ∈ D → k ∈ E := fun hk => de hk
      simp only [V, Finset.mem_insert, Finset.mem_union]
      tauto
    change F (V E)
    rw [← e]
    exact h
  have one (D U : Finset I) (dk : D ⊆ K) (nd : ¬ G D)
      (fresh : ∀ i ∈ U, i ∈ K ∧ i ∉ D)
      (up : ∀ i ∈ U, G (insert i D)) : U.card ≤ 1 := by
    have bd : b ∉ D := fun h => bk (dk h)
    have be : (V D).erase b = D ∪ X :=
      Finset.erase_insert (by simp [bd, bx])
    have cost := cap (V D) U {b} nd (by
      intro i hi
      obtain ⟨ik, id'⟩ := fresh i hi
      have ib : i ≠ b := fun h => bk (h ▸ ik)
      have ix : i ∉ X := fun h => Finset.disjoint_left.mp sep h ik
      refine ⟨by simp [V, ib, id', ix], ?_⟩
      have e : insert i (V D) = V (insert i D) := by
        ext k
        simp only [V, Finset.mem_insert, Finset.mem_union]
        tauto
      rw [e]
      exact up i hi) (by
        intro i hi
        have h := Finset.mem_singleton.mp hi
        subst i
        exact ⟨by simp [V], by rw [be]; exact lower D dk⟩)
    simp only [Finset.card_singleton] at cost
    omega
  by_cases top : G K
  · right
    let R := K.filter fun i => ¬ G (K.erase i)
    have characterize (D : Finset I) (dk : D ⊆ K) : G D ↔ R ⊆ D := by
      constructor
      · intro gd i hi
        by_contra ni
        have sub : D ⊆ K.erase i := by
          intro j hj
          exact Finset.mem_erase.mpr ⟨fun h => ni (h ▸ hj), dk hj⟩
        exact (Finset.mem_filter.mp hi).2 (lift sub (Finset.erase_subset _ _) gd)
      · intro rd
        by_contra nd
        let candidates := K.powerset.filter fun M => D ⊆ M ∧ ¬ G M
        have start : D ∈ candidates :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr dk, Finset.Subset.rfl, nd⟩
        obtain ⟨M, hm, largest⟩ :=
          Finset.exists_max_image candidates (fun A => A.card) ⟨D, start⟩
        have mk := Finset.mem_powerset.mp (Finset.mem_filter.mp hm).1
        obtain ⟨dm, nm⟩ := (Finset.mem_filter.mp hm).2
        have grow (i : I) (hi : i ∈ K \ M) : G (insert i M) := by
          obtain ⟨ik, im⟩ := Finset.mem_sdiff.mp hi
          by_contra no
          have ins : insert i M ⊆ K := by
            intro j hj
            rcases Finset.mem_insert.mp hj with h | h
            · subst j
              exact ik
            · exact mk h
          have eligible : insert i M ∈ candidates := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr ins, (fun _ hj => Finset.mem_insert_of_mem (dm hj)), no⟩
          have bad := largest (insert i M) eligible
          simpa [im] using bad
        have small := one M (K \ M) mk nm (fun _ hi => Finset.mem_sdiff.mp hi) grow
        have nonempty : (K \ M).Nonempty := by
          by_contra empty
          have km : K ⊆ M := by
            intro i hi
            by_contra h
            exact empty ⟨i, Finset.mem_sdiff.mpr ⟨hi,h⟩⟩
          exact nm ((Finset.Subset.antisymm km mk) ▸ top)
        have pos := Finset.card_pos.mpr nonempty
        obtain ⟨i, eqi⟩ := Finset.card_eq_one.mp (show (K \ M).card = 1 by omega)
        have hi : i ∈ K \ M := by rw [eqi]; simp
        obtain ⟨ik, im⟩ := Finset.mem_sdiff.mp hi
        have erase : K.erase i = M := by
          ext j
          constructor
          · intro hj
            by_contra nj
            have m : j ∈ K \ M :=
              Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hj).2,nj⟩
            rw [eqi] at m
            exact (Finset.mem_erase.mp hj).1 (Finset.mem_singleton.mp m)
          · intro hj
            exact Finset.mem_erase.mpr ⟨fun h => im (h ▸ hj), mk hj⟩
        have ir : i ∈ R := Finset.mem_filter.mpr ⟨ik, by simpa [erase] using nm⟩
        exact im (dm (rd ir))
    refine ⟨R, Finset.filter_subset _ _, ?_, characterize⟩
    by_contra empty
    have r0 : R ⊆ ∅ := by
      intro i hi
      exact (empty ⟨i,hi⟩).elim
    have g0 := (characterize ∅ (Finset.empty_subset _)).mpr r0
    exact spoiled (by simpa [G, V] using g0)
  · exact Or.inl (fun _ dk gd => top (lift dk Finset.Subset.rfl gd))

/-- With two accepting singleton sheets, deleting at most one more clean
coordinate leaves a wholly rejecting face. Thus at budget `(3,2)` the two
singletons, their at most eight guards, and at most one further coordinate
suffice to hit every accepting block. -/
theorem two_sheet_core (cap : RejectBudget F) (S K : Finset I)
    (sc : S.card = 2) (sep : Disjoint S K) (zero : ¬ F ∅)
    (sheet : ∀ D ⊆ K, ∀ i ∈ S, F (insert i D)) :
    ∃ M ⊆ K, (K \ M).card ≤ 1 ∧ ∀ D ⊆ M, ¬ F D := by
  classical
  let candidates := K.powerset.filter fun A => ¬ F A
  have hz : ∅ ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), zero⟩
  obtain ⟨M, hm, largest⟩ :=
    Finset.exists_max_image candidates (fun A => A.card) ⟨∅, hz⟩
  have mk := Finset.mem_powerset.mp (Finset.mem_filter.mp hm).1
  have nm := (Finset.mem_filter.mp hm).2
  have grow (i : I) (ik : i ∈ K) (im : i ∉ M) : F (insert i M) := by
    by_contra no
    have sub : insert i M ⊆ K := by
      intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        exact ik
      · exact mk h
    have eligible : insert i M ∈ candidates :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, no⟩
    have bad := largest (insert i M) eligible
    simpa [im] using bad
  have sd : Disjoint S (K \ M) := by
    apply Finset.disjoint_left.mpr
    intro i hs hd
    exact Finset.disjoint_left.mp sep hs (Finset.mem_sdiff.mp hd).1
  have cost := cap M (S ∪ (K \ M)) ∅ nm (by
    intro i hi
    rcases Finset.mem_union.mp hi with hs | hd
    · exact ⟨fun h => Finset.disjoint_left.mp sep hs (mk h), sheet M mk i hs⟩
    · obtain ⟨ik, im⟩ := Finset.mem_sdiff.mp hd
      exact ⟨im, grow i ik im⟩) (by simp)
  rw [Finset.card_union_of_disjoint sd, sc] at cost
  simp only [Finset.card_empty, mul_zero, add_zero] at cost
  refine ⟨M, mk, by omega, ?_⟩
  intro D dm fd
  have neighbors (i : I) (hi : i ∈ M) : F (insert i D) := by
    by_cases id' : i ∈ D
    · simpa only [Finset.insert_eq_of_mem id'] using fd
    by_contra no
    have sub : insert i D ⊆ K := by
      intro j hj
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        exact mk hi
      · exact mk (dm h)
    have bad := cap (insert i D) S {i} no (by
      intro j hj
      exact ⟨fun h => Finset.disjoint_left.mp sep hj (sub h),
        sheet (insert i D) sub j hj⟩) (by
      intro j hj
      have e := Finset.mem_singleton.mp hj
      subst j
      exact ⟨Finset.mem_insert_self _ _, by rwa [Finset.erase_insert id']⟩)
    rw [sc, Finset.card_singleton] at bad
    omega
  have full := fill cap M D fd neighbors
  rwa [Finset.union_eq_left.mpr dm] at full

end GuardPrincipal
```
