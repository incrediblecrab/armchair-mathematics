```lean
namespace SingleSheetCut

variable {I : Type} [DecidableEq I] {F : Finset I → Prop}

def RejectBudget (F : Finset I → Prop) : Prop :=
  ∀ A U D : Finset I, ¬ F A →
    (∀ i ∈ U, i ∉ A ∧ F (insert i A)) →
    (∀ i ∈ D, i ∈ A ∧ F (A.erase i)) →
    U.card + 2 * D.card ≤ 3

def AcceptBudget (F : Finset I → Prop) : Prop :=
  ∀ A U D : Finset I, F A →
    (∀ i ∈ U, i ∉ A ∧ ¬ F (insert i A)) →
    (∀ i ∈ D, i ∈ A ∧ ¬ F (A.erase i)) →
    U.card + 2 * D.card ≤ 6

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
    · obtain rfl := Finset.mem_singleton.mp h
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

noncomputable def guards (F : Finset I → Prop) (W B : Finset I) : Finset I :=
  W.filter fun i => ¬ F (insert i B)

private theorem guard_mem {W B : Finset I} {i : I} :
    i ∈ guards F W B ↔ i ∈ W ∧ ¬ F (insert i B) := by
  simp [guards]

private theorem guard_budget (acc : AcceptBudget F) {B : Finset I} (fb : F B)
    (minimal : ∀ i ∈ B, ¬ F (B.erase i)) (W : Finset I) :
    (guards F W B).card + 2 * B.card ≤ 6 := by
  apply acc B (guards F W B) B fb
  · intro i hi
    have no := (guard_mem.mp hi).2
    exact ⟨fun ib => no (by simpa only [Finset.insert_eq_of_mem ib] using fb), no⟩
  · exact fun i hi => ⟨hi, minimal i hi⟩

private theorem minimize {T : Finset I} (ft : F T) :
    ∃ B ⊆ T, F B ∧ ∀ i ∈ B, ¬ F (B.erase i) := by
  classical
  let L := T.powerset.filter F
  have ht : T ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ft⟩
  obtain ⟨B, hb, small⟩ := Finset.exists_min_image L (fun A => A.card) ⟨T, ht⟩
  have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1
  refine ⟨B, sub, (Finset.mem_filter.mp hb).2, ?_⟩
  intro i hi fe
  have he : B.erase i ∈ L := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset _ _) sub), fe⟩
  have h : B.card ≤ (B.erase i).card := small _ he
  exact (not_lt_of_ge h) (Finset.card_erase_lt_of_mem hi)

def NoReturn (F : Finset I → Prop) (W : Finset I) : Prop :=
  ∀ A ⊆ W, ∀ i ∈ W, ∀ j ∈ W,
    F A → ¬ F (insert i A) → ¬ F (insert j (insert i A))

/-- On a face forbidding an ascending true-false-true path, an accepting
top rules out even one guard of a term with at most two guards. -/
theorem no_guards_below_true_top (cap : RejectBudget F) {W B : Finset I}
    (nr : NoReturn F W) (bw : B ⊆ W) (fb : F B) (fw : F W)
    (small : (guards F W B).card ≤ 2) :
    ∀ c ∈ W, F (insert c B) := by
  classical
  let G := guards F W B
  let D := W \ G
  have gw : G ⊆ W := fun _ h => (guard_mem.mp h).1
  have dw : D ⊆ W := fun _ h => (Finset.mem_sdiff.mp h).1
  have bd : B ⊆ D := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨bw hi, fun h =>
      (guard_mem.mp h).2 (by simpa only [Finset.insert_eq_of_mem hi] using fb)⟩
  have good (E : Finset I) (ed : E ⊆ D) : F (E ∪ B) := by
    apply fill cap E B fb
    intro i hi
    obtain ⟨iw, ig⟩ := Finset.mem_sdiff.mp (ed hi)
    by_contra bad
    exact ig (guard_mem.mpr ⟨iw, bad⟩)
  intro c cw
  by_contra no
  have cg : c ∈ G := guard_mem.mpr ⟨cw, no⟩
  have strip (E : Finset I) : E ⊆ D → ¬ F (insert c (E ∪ B)) := by
    induction E using Finset.induction_on with
    | empty => intro _; simpa using no
    | @insert j E hj ih =>
      intro sub
      have ed : E ⊆ D := fun _ h => sub (Finset.mem_insert_of_mem h)
      have jw := dw (sub (Finset.mem_insert_self j E))
      have ew : E ∪ B ⊆ W := by
        intro k hk
        rcases Finset.mem_union.mp hk with h | h
        · exact dw (ed h)
        · exact bw h
      have stop := nr (E ∪ B) ew c cw j jw (good E ed) (ih ed)
      have e : insert c (insert j E ∪ B) = insert j (insert c (E ∪ B)) := by
        ext k
        simp only [Finset.mem_insert, Finset.mem_union]
        tauto
      rwa [e]
  have fd : F D := by simpa only [Finset.union_eq_left.mpr bd] using good D Finset.Subset.rfl
  have nc : ¬ F (insert c D) := by
    simpa only [Finset.union_eq_left.mpr bd] using strip D Finset.Subset.rfl
  have cover : G ∪ D = W := by
    ext i
    have h : i ∈ G → i ∈ W := fun hi => gw hi
    simp only [D, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have tail : G.erase c ∪ insert c D = W := calc
    _ = insert c (G.erase c) ∪ D := by
      ext i
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    _ = G ∪ D := by rw [Finset.insert_erase cg]
    _ = W := cover
  have sz : G.card ≤ 2 := small
  have er := Finset.card_erase_of_mem cg
  by_cases z : (G.erase c).card = 0
  · have e := Finset.card_eq_zero.mp z
    have top : insert c D = W := by simpa [e] using tail
    exact nc (top.symm ▸ fw)
  · obtain ⟨j, ej⟩ := Finset.card_eq_one.mp (show (G.erase c).card = 1 by omega)
    have jg : j ∈ G.erase c := by rw [ej]; simp
    have top : insert j (insert c D) = W := by simpa [ej] using tail
    exact nr D dw c cw j (gw (Finset.mem_erase.mp jg).2) fd nc (top.symm ▸ fw)

/-- At budget `(3,2)`, exactly one accepting singleton gives a zero
certificate of size at most nine, not merely a bound on disjoint blocks. -/
theorem one_singleton_cover (cap : RejectBudget F) (acc : AcceptBudget F)
    (zero : ¬ F ∅) (Ω : Finset I) (a : I) (fa : F {a})
    (unique : ∀ i ∈ Ω, F {i} → i = a) :
    ∃ Z : Finset I, Z.card ≤ 9 ∧ ∀ T ⊆ Ω, F T → (T ∩ Z).Nonempty := by
  classical
  let H := insert a (guards F Ω {a})
  let K := Ω \ H
  have ha : a ∈ H := Finset.mem_insert_self _ _
  have kw : K ⊆ Ω := fun _ h => (Finset.mem_sdiff.mp h).1
  have ak : a ∉ K := fun h => (Finset.mem_sdiff.mp h).2 ha
  have sg := guard_budget acc fa (by
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    simpa using zero) Ω
  simp only [Finset.card_singleton] at sg
  have hs : H.card ≤ 5 := by
    by_cases h : a ∈ guards F Ω {a}
    · simp only [H, Finset.insert_eq_of_mem h]; omega
    · simp [H, h]; omega
  have sheet (A : Finset I) (sub : A ⊆ K) : F (insert a A) := by
    have yes := fill cap A {a} fa (fun i hi => by
      obtain ⟨iw, ih⟩ := Finset.mem_sdiff.mp (sub hi)
      by_contra no
      exact ih (Finset.mem_insert_of_mem (guard_mem.mpr ⟨iw,no⟩)))
    have e : A ∪ {a} = insert a A := by ext k; simp [or_comm]
    rwa [e] at yes
  have reduced (A U D : Finset I) (asub : A ⊆ K) (usub : U ⊆ K)
      (no : ¬ F A)
      (up : ∀ i ∈ U, i ∉ A ∧ F (insert i A))
      (down : ∀ i ∈ D, i ∈ A ∧ F (A.erase i)) :
      U.card + 2 * D.card ≤ 2 := by
    have au : a ∉ U := fun h => ak (usub h)
    have cost := cap A (insert a U) D no (by
      intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · subst i
        exact ⟨fun h => ak (asub h), sheet A asub⟩
      · exact up i h) down
    simp [au] at cost
    omega
  have turn : NoReturn F K := by
    intro A sub i ik j jk fA stop resume
    have ia : i ∉ A := fun h => stop (by simpa only [Finset.insert_eq_of_mem h] using fA)
    have jf : j ∉ insert i A := fun h =>
      stop (by simpa only [Finset.insert_eq_of_mem h] using resume)
    have bad := reduced (insert i A) {j} {i} (by
      intro k hk
      rcases Finset.mem_insert.mp hk with h | h
      · subst k; exact ik
      · exact sub h) (Finset.singleton_subset_iff.mpr jk) stop (by
        intro k hk
        obtain rfl := Finset.mem_singleton.mp hk
        exact ⟨jf,resume⟩) (by
        intro k hk
        obtain rfl := Finset.mem_singleton.mp hk
        exact ⟨Finset.mem_insert_self _ _, by rwa [Finset.erase_insert ia]⟩)
    simp at bad
  have small {B : Finset I} (bk : B ⊆ K) (fB : F B)
      (minimal : ∀ i ∈ B, ¬ F (B.erase i)) (V : Finset I) :
      (guards F V B).card ≤ 2 := by
    have ge : 2 ≤ B.card := by
      by_contra! h
      by_cases z : B.card = 0
      · exact zero (Finset.card_eq_zero.mp z ▸ fB)
      · obtain ⟨i, e⟩ := Finset.card_eq_one.mp (show B.card = 1 by omega)
        have ib : i ∈ B := by rw [e]; simp
        have eq := unique i (kw (bk ib)) (e ▸ fB)
        exact ak (eq ▸ bk ib)
    have charge := guard_budget acc fB minimal V
    omega
  by_cases existsK : ∃ T ⊆ K, F T
  · obtain ⟨T, tk, ft⟩ := existsK
    obtain ⟨B, bt, fB, minB⟩ := minimize ft
    have bk := Finset.Subset.trans bt tk
    let E := guards F K B
    let W := K \ E
    have wk : W ⊆ K := fun _ h => (Finset.mem_sdiff.mp h).1
    have be : B ⊆ W := by
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨bk hi, fun h =>
        (guard_mem.mp h).2 (by simpa only [Finset.insert_eq_of_mem hi] using fB)⟩
    have top : F W := by
      have yes := fill cap W B fB (fun i hi => by
        obtain ⟨ik, ie⟩ := Finset.mem_sdiff.mp hi
        by_contra no
        exact ie (guard_mem.mpr ⟨ik,no⟩))
      simpa only [Finset.union_eq_left.mpr be] using yes
    have localturn : NoReturn F W := fun A aw i iw j jw =>
      turn A (Finset.Subset.trans aw wk) i (wk iw) j (wk jw)
    let L := W.powerset.filter fun A => ¬ F A
    have empty : ∅ ∈ L := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),zero⟩
    obtain ⟨M, hm, largest⟩ := Finset.exists_max_image L (fun A => A.card) ⟨∅,empty⟩
    have mw := Finset.mem_powerset.mp (Finset.mem_filter.mp hm).1
    have nm := (Finset.mem_filter.mp hm).2
    have cost := reduced M (W \ M) ∅ (Finset.Subset.trans mw wk)
      (fun _ h => wk (Finset.mem_sdiff.mp h).1) nm (by
        intro i hi
        obtain ⟨iw, im⟩ := Finset.mem_sdiff.mp hi
        refine ⟨im, ?_⟩
        by_contra no
        have sub : insert i M ⊆ W := by
          intro k hk
          rcases Finset.mem_insert.mp hk with h | h
          · subst k; exact iw
          · exact mw h
        have hel : insert i M ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub,no⟩
        have bad := largest _ hel
        simpa [im] using bad) (by simp)
    simp only [Finset.card_empty, mul_zero, add_zero] at cost
    have core (A : Finset I) (am : A ⊆ M) : ¬ F A := by
      intro fA
      obtain ⟨C, ca, fC, minC⟩ := minimize fA
      have cm := Finset.Subset.trans ca am
      have cw := Finset.Subset.trans cm mw
      have yes := no_guards_below_true_top cap localturn cw fC top
        (small (Finset.Subset.trans cw wk) fC minC W)
      have full := fill cap M C fC (fun i hi => yes i (mw hi))
      exact nm (by simpa only [Finset.union_eq_left.mpr cm] using full)
    refine ⟨(H ∪ E) ∪ (W \ M), ?_, ?_⟩
    · have h₁ := Finset.card_union_le H E
      have h₂ := Finset.card_union_le (H ∪ E) (W \ M)
      have es : E.card ≤ 2 := small bk fB minB K
      omega
    · intro A aw fA
      by_contra miss
      apply core A _ fA
      intro i hi
      have out : i ∉ (H ∪ E) ∪ (W \ M) := fun h =>
        miss ⟨i, Finset.mem_inter.mpr ⟨hi,h⟩⟩
      have ih : i ∉ H := fun h => out (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have ie : i ∉ E := fun h => out (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have iw : i ∈ W := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨aw hi,ih⟩,ie⟩
      by_contra im
      exact out (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨iw,im⟩))
  · refine ⟨H, by omega, ?_⟩
    intro T tw ft
    by_contra miss
    apply existsK
    refine ⟨T, ?_, ft⟩
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨tw hi, fun hh => miss ⟨i, Finset.mem_inter.mpr ⟨hi,hh⟩⟩⟩

end SingleSheetCut
```
