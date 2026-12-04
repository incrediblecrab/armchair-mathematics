```lean
namespace GuardPrincipal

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
  rw [Finset.union_eq_left.mpr dm] at full
  exact nm full

variable [Fintype I]

noncomputable def guards (F : Finset I → Prop) (a : I) : Finset I :=
  Finset.univ.filter fun i => ¬ F (insert i {a})

private theorem mem_guards (i a : I) :
    i ∈ guards F a ↔ ¬ F (insert i {a}) := by
  simp [guards]

private theorem clean_accept (cap : RejectBudget F) (a : I) (fa : F {a})
    (D : Finset I) (clean : ∀ i ∈ D, i ∉ guards F a) : F (insert a D) := by
  classical
  have h := fill cap D {a} fa (fun i hi => by
    by_contra no
    exact clean i hi ((mem_guards i a).mpr no))
  have e : D ∪ {a} = insert a D := by ext k; simp [or_comm]
  rwa [e] at h

private theorem guard_card (cap : AcceptBudget F) (zero : ¬ F ∅)
    (a : I) (fa : F {a}) : (guards F a).card ≤ 4 := by
  classical
  have h := cap {a} (guards F a) {a} fa (by
    intro i hi
    have no := (mem_guards i a).mp hi
    refine ⟨?_, no⟩
    intro e
    obtain rfl := Finset.mem_singleton.mp e
    exact no (by simpa using fa)) (by
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    exact ⟨by simp, by simpa using zero⟩)
  simp only [Finset.card_singleton] at h
  omega

/-- If `c` spoils exactly the `a` singleton, then adding `c` to any
guard-free set not containing either singleton gives a rejecting input. -/
theorem pure_guard_rejects (cap : RejectBudget F) {a b c : I}
    (ab : a ≠ b) (fa : F {a}) (fb : F {b})
    (hit : c ∈ guards F a) (miss : c ∉ guards F b) (A : Finset I)
    (clean : ∀ i ∈ A, i ≠ a ∧ i ≠ b ∧ i ∉ guards F a ∧ i ∉ guards F b) :
    ¬ F (insert c A) := by
  classical
  have pair (v w : I) (vw : v ≠ w) (fv : F {v}) (fw : F {w}) :
      F (insert v {w}) := by
    simpa using join_square cap (∅ : Finset I) vw
      (by simpa using fv) (by simpa using fw)
  have no := (mem_guards c a).mp hit
  have ca : c ≠ a := by rintro rfl; exact no (by simpa using fa)
  have cb : c ≠ b := by rintro rfl; exact no (pair _ _ ab.symm fb fa)
  let V (D : Finset I) := insert c (insert a D)
  have fresh (D : Finset I) (dk : D ⊆ A) : a ∉ D ∧ b ∉ D ∧ c ∉ D :=
    ⟨fun h => (clean _ (dk h)).1 rfl, fun h => (clean _ (dk h)).2.1 rfl,
     fun h => (clean _ (dk h)).2.2.1 hit⟩
  have down (D : Finset I) (dk : D ⊆ A) : c ∈ V D ∧ F ((V D).erase c) := by
    have e : (V D).erase c = insert a D :=
      Finset.erase_insert (by simp [ca, (fresh D dk).2.2])
    rw [e]
    exact ⟨by simp [V], clean_accept cap a fa D (fun i hi => (clean i (dk hi)).2.2.1)⟩
  have up (D : Finset I) (dk : D ⊆ A) : b ∉ V D ∧ F (insert b (V D)) := by
    refine ⟨by simp [V, cb.symm, ab.symm, (fresh D dk).2.1], ?_⟩
    apply clean_accept cap b fb
    intro i hi
    rcases Finset.mem_insert.mp hi with h | hi
    · subst i; exact miss
    rcases Finset.mem_insert.mp hi with h | hi
    · subst i
      exact fun ha => (mem_guards a b).mp ha (pair _ _ ab fa fb)
    exact (clean i (dk hi)).2.2.2
  have blocked (D : Finset I) : D ⊆ A → ¬ F (V D) := by
    induction D using Finset.induction_on with
    | empty => intro _; simpa [V] using no
    | @insert i D id' ih =>
      intro hk new
      have dk : D ⊆ A := fun _ h => hk (Finset.mem_insert_of_mem h)
      have ik := hk (Finset.mem_insert_self i D)
      obtain ⟨ia, ib, iga, _⟩ := clean i ik
      have ic : i ≠ c := by rintro rfl; exact iga hit
      have e : insert i (V D) = V (insert i D) := by
        ext k
        simp only [V, Finset.mem_insert]
        tauto
      have bad := cap (V D) {i,b} {c} (ih dk) (by
        intro j hj
        rcases Finset.mem_insert.mp hj with h | h
        · subst j
          exact ⟨by simp [V, ic, ia, id'], by rwa [e]⟩
        · obtain rfl := Finset.mem_singleton.mp h
          exact up D dk) (by
        intro j hj
        obtain rfl := Finset.mem_singleton.mp hj
        exact down D dk)
      simp [ib] at bad
  intro fc
  have ea : (V A).erase a = insert c A := by
    change (insert c (insert a A)).erase a = insert c A
    rw [Finset.insert_comm c a]
    exact Finset.erase_insert (by simp [ca.symm, (fresh A Finset.Subset.rfl).1])
  have bad := cap (V A) ∅ {a,c} (blocked A Finset.Subset.rfl) (by simp) (by
    intro j hj
    rcases Finset.mem_insert.mp hj with h | h
    · subst j
      exact ⟨by simp [V], by rwa [ea]⟩
    · obtain rfl := Finset.mem_singleton.mp h
      exact down A Finset.Subset.rfl)
  simp [ca.symm] at bad

/-- Twice the unit price on at most three coordinates, plus one price unit
per guard incidence, covers every accepting set to depth two. -/
theorem two_sheet_price (cap : RejectBudget F) (zero : ¬ F ∅)
    {a b : I} (ab : a ≠ b) (fa : F {a}) (fb : F {b}) :
    ∃ Q : Finset I, Q.card ≤ 3 ∧ ∀ T : Finset I, F T →
      2 ≤ 2 * (T ∩ Q).card + (T ∩ guards F a).card + (T ∩ guards F b).card := by
  classical
  let S : Finset I := {a,b}
  let K := Finset.univ.filter fun i : I =>
    i ≠ a ∧ i ≠ b ∧ i ∉ guards F a ∧ i ∉ guards F b
  have kin (i : I) :
      i ∈ K ↔ i ≠ a ∧ i ≠ b ∧ i ∉ guards F a ∧ i ∉ guards F b := by simp [K]
  have sc : S.card = 2 := by simp [S, ab]
  have sin (i : I) : i ∈ S ↔ i = a ∨ i = b := by simp [S]
  have sep : Disjoint S K := by
    apply Finset.disjoint_left.mpr
    intro i hs hk
    rcases (sin i).mp hs with h | h
    · exact ((kin i).mp hk).1 h
    · exact ((kin i).mp hk).2.1 h
  obtain ⟨M, _, small, core⟩ := two_sheet_core cap S K sc sep zero (by
    intro D dk i hi
    rcases (sin i).mp hi with h | h
    · subst i; exact clean_accept cap a fa D (fun j hj => ((kin j).mp (dk hj)).2.2.1)
    · subst i; exact clean_accept cap b fb D (fun j hj => ((kin j).mp (dk hj)).2.2.2))
  let Q := S ∪ (K \ M)
  have qs : Q.card ≤ S.card + (K \ M).card := Finset.card_union_le _ _
  refine ⟨Q, by omega, ?_⟩
  intro T ft
  by_contra! low
  have out (i : I) (hi : i ∈ T) : i ∉ Q := by
    intro hq
    have pos := Finset.card_pos.mpr
      (show (T ∩ Q).Nonempty from ⟨i, Finset.mem_inter.mpr ⟨hi,hq⟩⟩)
    omega
  have avoid (i : I) (hi : i ∈ T) : i ≠ a ∧ i ≠ b := by
    have ns : i ∉ S := fun hs => out i hi (Finset.mem_union.mpr (Or.inl hs))
    rw [sin] at ns
    tauto
  have empty_guard (Z : Finset I) (z : (T ∩ Z).card = 0) (i : I) (hi : i ∈ T) :
      i ∉ Z := by
    intro hz
    have pos := Finset.card_pos.mpr
      (show (T ∩ Z).Nonempty from ⟨i, Finset.mem_inter.mpr ⟨hi,hz⟩⟩)
    omega
  have single (v w : I) (vw : v ≠ w) (fv : F {v}) (fw : F {w})
      (skip : ∀ i ∈ T, i ≠ v ∧ i ≠ w)
      (one : (T ∩ guards F v).card = 1) (none : (T ∩ guards F w).card = 0) : False := by
    obtain ⟨c, eqc⟩ := Finset.card_eq_one.mp one
    have hc : c ∈ T ∩ guards F v := by rw [eqc]; simp
    obtain ⟨ct, hit⟩ := Finset.mem_inter.mp hc
    have ban := pure_guard_rejects cap vw fv fw hit (empty_guard _ none c ct)
      (T.erase c) (by
        intro i hi
        obtain ⟨ic, it⟩ := Finset.mem_erase.mp hi
        refine ⟨(skip i it).1, (skip i it).2, ?_, empty_guard _ none i it⟩
        intro hg
        have h : i ∈ T ∩ guards F v := Finset.mem_inter.mpr ⟨it,hg⟩
        rw [eqc] at h
        exact ic (Finset.mem_singleton.mp h))
    exact ban (by rwa [Finset.insert_erase ct])
  by_cases za : (T ∩ guards F a).card = 0
  · by_cases zb : (T ∩ guards F b).card = 0
    · apply core T _ ft
      intro i hi
      have ik := (kin i).mpr ⟨(avoid i hi).1, (avoid i hi).2,
        empty_guard _ za i hi, empty_guard _ zb i hi⟩
      by_contra im
      exact out i hi (Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨ik,im⟩)))
    · exact single b a ab.symm fb fa (fun i hi => ⟨(avoid i hi).2, (avoid i hi).1⟩)
        (by omega) za
  · exact single a b ab fa fb avoid (by omega) (by omega)

/-- At the weighted budget `(3,2)`, two accepting singletons limit
fractional mass to seven, even for overlapping nonminimal blocks. -/
theorem two_singletons_mass_le_seven {J : Type} (L : Finset J)
    (T : J → Finset I) (w : J → ℝ)
    (cap : RejectBudget F) (acc : AcceptBudget F) (zero : ¬ F ∅)
    {a b : I} (ab : a ≠ b) (fa : F {a}) (fb : F {b})
    (hw : ∀ j ∈ L, 0 ≤ w j) (ft : ∀ j ∈ L, F (T j))
    (load : ∀ i, (∑ j ∈ L, if i ∈ T j then w j else 0) ≤ 1) :
    (∑ j ∈ L, w j) ≤ 7 := by
  classical
  obtain ⟨Q, qs, cover⟩ := two_sheet_price cap zero ab fa fb
  have charge (Z : Finset I) :
      (∑ j ∈ L, w j * ((T j ∩ Z).card : ℝ)) ≤ Z.card := by
    calc
      _ = ∑ j ∈ L, ∑ i ∈ Z, if i ∈ T j then w j else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter]
        have e : Z.filter (fun i => i ∈ T j) = T j ∩ Z := by ext i; simp [and_comm]
        rw [e]
        simp [mul_comm]
      _ = ∑ i ∈ Z, ∑ j ∈ L, if i ∈ T j then w j else 0 := Finset.sum_comm
      _ ≤ ∑ _i ∈ Z, (1 : ℝ) := Finset.sum_le_sum (fun i _ => load i)
      _ = _ := by simp
  have price (j : J) (hj : j ∈ L) :
      2 * w j ≤ 2 * (w j * ((T j ∩ Q).card : ℝ)) +
        w j * ((T j ∩ guards F a).card : ℝ) + w j * ((T j ∩ guards F b).card : ℝ) := by
    have h : (2 : ℝ) ≤ 2 * ((T j ∩ Q).card : ℝ) +
        ((T j ∩ guards F a).card : ℝ) + ((T j ∩ guards F b).card : ℝ) := by
      exact_mod_cast cover (T j) (ft j hj)
    nlinarith only [mul_nonneg (hw j hj) (sub_nonneg.mpr h)]
  have total := Finset.sum_le_sum price
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  have cq : (Q.card : ℝ) ≤ 3 := by exact_mod_cast qs
  have ca : ((guards F a).card : ℝ) ≤ 4 := by exact_mod_cast guard_card acc zero a fa
  have cb : ((guards F b).card : ℝ) ≤ 4 := by exact_mod_cast guard_card acc zero b fb
  linarith only [total, charge Q, charge (guards F a), charge (guards F b), cq, ca, cb]

end GuardPrincipal
```
