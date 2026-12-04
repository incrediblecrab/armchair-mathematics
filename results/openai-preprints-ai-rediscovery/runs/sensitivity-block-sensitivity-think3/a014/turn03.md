```lean
namespace GuardPacking

variable {I R : Type} [DecidableEq I] [DecidableEq R]

def Square (ok : Finset I → Prop) :=
  ∀ X i j, ok X → ok (insert i X) → ok (insert j X) → ok (insert j (insert i X))

def UniqueRepair (ok : Finset I → Prop) :=
  ∀ X k, ok X → ¬ ok (insert k X) → ∀ i j,
    ok (insert i (insert k X)) → ok (insert j (insert k X)) → i = j

inductive Path (ok : Finset I → Prop) (X : Finset I) : Finset I → Prop where
  | start (h : ok X) : Path ok X X
  | step {Y : Finset I} (p : Path ok X Y) (i : I) (h : ok (insert i Y)) :
      Path ok X (insert i Y)

variable {ok : Finset I → Prop} {X Y Z : Finset I}

private theorem good (p : Path ok X Y) : ok Y := by
  cases p with
  | start h => exact h
  | step _ _ h => exact h

private theorem sub (p : Path ok X Y) : X ⊆ Y := by
  induction p with
  | start => exact Finset.Subset.rfl
  | step _ i _ ih => exact ih.trans (Finset.subset_insert i _)

private theorem trans (p : Path ok X Y) (q : Path ok Y Z) : Path ok X Z := by
  induction q with
  | start => exact p
  | step _ i hi ih => exact .step ih i hi

private theorem liftP (sq : Square ok) (p : Path ok X Y) (i : I) (hi : ok (insert i X)) :
    Path ok (insert i X) (insert i Y) := by
  induction p with
  | start => exact .start hi
  | @step T p j hj ih =>
    rw [Finset.insert_comm i j]
    exact .step ih j (sq T i j (good p) (good ih) hj)

private theorem merge (sq : Square ok) (p : Path ok X Y) (q : Path ok X Z) :
    Path ok Y (Y ∪ Z) ∧ Path ok Z (Y ∪ Z) := by
  induction q with
  | start =>
    rw [Finset.union_eq_left.mpr (sub p)]
    exact ⟨.start (good p), p⟩
  | @step T q i hi ih =>
    have v := liftP sq ih.2 i hi
    have e : Y ∪ insert i T = insert i (Y ∪ T) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [e]
    exact ⟨.step ih.1 i (good v), v⟩

private theorem ins_sub {T D : Finset I} {i : I} (hi : i ∈ D) (h : T ⊆ D) :
    insert i T ⊆ D := by
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact hi
  · exact h hj

private theorem mandatory (sq : Square ok) (ur : UniqueRepair ok)
    (X E : Finset I) (k : I) (hXE : X ⊆ E) (hX : ok X)
    (locked : ¬ ok (insert k X))
    (accessible : ∃ Z ⊆ E, k ∈ Z ∧ Path ok X Z) :
    ∃ t ∈ E, t ∉ X ∧ t ≠ k ∧
      ∀ Z ⊆ E, k ∈ Z → Path ok X Z → t ∈ Z := by
  classical
  let pool := E.powerset.filter fun D => Path ok X D ∧ ¬ ok (insert k D)
  have mem_pool (D : Finset I) :
      D ∈ pool ↔ D ⊆ E ∧ Path ok X D ∧ ¬ ok (insert k D) := by
    simp only [pool, Finset.mem_filter, Finset.mem_powerset]
  have hxpool : X ∈ pool := (mem_pool X).mpr ⟨hXE, .start hX, locked⟩
  obtain ⟨D, hmD, hmax⟩ :=
    Finset.exists_max_image pool (fun D : Finset I => D.card) ⟨X, hxpool⟩
  obtain ⟨hDE, pD, blocked⟩ := (mem_pool D).mp hmD
  have nk : k ∉ D := by
    intro h
    exact blocked (by simpa only [Finset.insert_eq_of_mem h] using good pD)
  have repair (t : I) (ht : t ∈ E) (nt : t ∉ D) (htD : ok (insert t D)) :
      ok (insert t (insert k D)) := by
    rw [Finset.insert_comm t k]
    by_contra hl
    have hm : insert t D ∈ pool :=
      (mem_pool _).mpr ⟨ins_sub ht hDE, .step pD t htD, hl⟩
    have hh : (insert t D).card ≤ D.card := hmax _ hm
    rw [Finset.card_insert_of_notMem nt] at hh
    omega
  have leave {Z : Finset I} (p : Path ok X Z) :
      ¬ Z ⊆ D → ∃ t ∈ Z, t ∉ D ∧ ok (insert t D) := by
    induction p with
    | start => exact fun hn => False.elim (hn (sub pD))
    | @step Y p t ht ih =>
      intro hn
      by_cases hYD : Y ⊆ D
      · have tail : Path ok Y D := by
          simpa only [Finset.union_eq_right.mpr hYD] using (merge sq p pD).1
        exact ⟨t, Finset.mem_insert_self _ _, fun h => hn (ins_sub h hYD),
          good (liftP sq tail t ht)⟩
      · obtain ⟨u, hu, nu, ou⟩ := ih hYD
        exact ⟨u, Finset.mem_insert_of_mem hu, nu, ou⟩
  obtain ⟨Z, hZE, hkZ, pZ⟩ := accessible
  obtain ⟨t, ht, nt, ot⟩ := leave pZ (fun h => nk (h hkZ))
  refine ⟨t, hZE ht, fun hx => nt (sub pD hx), ?_, ?_⟩
  · rintro rfl
    exact blocked ot
  · intro Y hY hkY q
    obtain ⟨u, hu, nu, ou⟩ := leave q (fun h => nk (h hkY))
    have same := ur D k (good pD) blocked t u
      (repair t (hZE ht) nt ot) (repair u (hY hu) nu ou)
    simpa only [same] using hu

private theorem reachCuts (sq : Square ok) (W : R → Finset I) (T : Finset R)
    (alive : ∀ i ∈ T, ok (W i))
    (cut : ∀ A B : Finset R, A ∪ B = T → A.Nonempty → B.Nonempty → Disjoint A B →
      ∃ i ∈ A, ∃ j ∈ B,
        Path ok (W i) (W i ∪ W j) ∧ Path ok (W j) (W i ∪ W j)) :
    ∀ i ∈ T, Path ok (W i) (T.biUnion W) := by
  classical
  intro i hi
  let nice (A : Finset R) := ∀ u ∈ A, Path ok (W u) (A.biUnion W)
  let pool := T.powerset.filter nice
  have mem_pool (A : Finset R) : A ∈ pool ↔ A ⊆ T ∧ nice A := by
    simp only [pool, Finset.mem_filter, Finset.mem_powerset]
  have one : ({i} : Finset R) ∈ pool := by
    apply (mem_pool _).mpr
    refine ⟨Finset.singleton_subset_iff.mpr hi, ?_⟩
    intro u hu
    have e := Finset.mem_singleton.mp hu
    subst u
    simpa using (Path.start (ok := ok) (X := W i) (alive i hi))
  obtain ⟨A, hmA, hmax⟩ :=
    Finset.exists_max_image pool (fun A : Finset R => A.card) ⟨_, one⟩
  obtain ⟨hAT, goodA⟩ := (mem_pool A).mp hmA
  have eq : A = T := by
    by_contra ne
    have extra : ∃ v ∈ T, v ∉ A := by
      by_contra! hall
      exact ne (Finset.Subset.antisymm hAT hall)
    obtain ⟨d, hd, nd⟩ := extra
    have h1 : ({i} : Finset R).card ≤ A.card := hmax _ one
    have na : A.Nonempty := Finset.card_pos.mp (by simpa using h1)
    have nb : (T \ A).Nonempty := ⟨d, Finset.mem_sdiff.mpr ⟨hd, nd⟩⟩
    have ab : A ∪ (T \ A) = T := by
      ext t
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (ht | ht)
        · exact hAT ht
        · exact ht.1
      · intro ht
        by_cases hh : t ∈ A
        · exact Or.inl hh
        · exact Or.inr ⟨ht, hh⟩
    have dis : Disjoint A (T \ A) :=
      Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h
    obtain ⟨u, hu, v, hv, pu, pv⟩ := cut A (T \ A) ab na nb dis
    have m := merge sq (goodA u hu) pu
    have eu : A.biUnion W ∪ (W u ∪ W v) = (insert v A).biUnion W := by
      ext z
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert]
      constructor
      · rintro (⟨t, ht, hz⟩ | hz | hz)
        · exact ⟨t, Or.inr ht, hz⟩
        · exact ⟨u, Or.inr hu, hz⟩
        · exact ⟨v, Or.inl rfl, hz⟩
      · rintro ⟨t, ht, hz⟩
        rcases ht with rfl | ht
        · exact Or.inr (Or.inr hz)
        · exact Or.inl ⟨t, ht, hz⟩
    rw [eu] at m
    have hm : insert v A ∈ pool := by
      apply (mem_pool _).mpr
      refine ⟨ins_sub (Finset.mem_sdiff.mp hv).1 hAT, ?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact trans pv m.2
      · exact trans (goodA t ht) m.1
    have hh : (insert v A).card ≤ A.card := hmax _ hm
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2] at hh
    omega
  subst A
  exact goodA i hi

private theorem boxPath (sq : Square ok) (hx : ok X) (T : Finset I)
    (free : ∀ i ∈ T, ok (insert i X)) : Path ok X (X ∪ T) := by
  induction T using Finset.induction_on with
  | empty => simpa using (Path.start (ok := ok) hx)
  | @insert i T hn ih =>
    have p := ih (fun k hk => free k (Finset.mem_insert_of_mem hk))
    have v := liftP sq p i (free i (Finset.mem_insert_self _ _))
    have e : X ∪ insert i T = insert i (X ∪ T) := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [e]
    exact .step p i (good v)

noncomputable def guards (ok : Finset I → Prop) (X Y : Finset I) : Finset I := by
  classical
  exact Y.filter fun k => ¬ ok (insert k X)

private theorem memG {k : I} : k ∈ guards ok X Y ↔ k ∈ Y ∧ ¬ ok (insert k X) := by
  classical
  simp only [guards, Finset.mem_filter]

private theorem meetPath (sq : Square ok) (hx : ok X) (hy : ok Y)
    (h : (guards ok X Y).card + (guards ok Y X).card < 2) :
    Path ok X (X ∪ Y) ∧ Path ok Y (X ∪ Y) := by
  classical
  have zero {U V : Finset I} (hu : ok U) (hz : (guards ok U V).card = 0) :
      Path ok U (U ∪ V) := by
    apply boxPath sq hu
    intro k hk
    by_contra hn
    have hp := Finset.card_pos.mpr
      (show (guards ok U V).Nonempty from ⟨k, memG.mpr ⟨hk, hn⟩⟩)
    omega
  have endok : ok (X ∪ Y) := by
    by_cases hz : (guards ok X Y).card = 0
    · exact good (zero hx hz)
    · rw [Finset.union_comm]
      exact good (zero hy (by omega))
  have one {U V : Finset I} (hu : ok U) (hv : ok (U ∪ V))
      (hs : (guards ok U V).card ≤ 1) : Path ok U (U ∪ V) := by
    by_cases hn : (guards ok U V).Nonempty
    · obtain ⟨k, hk⟩ := hn
      have pk : k ∈ V := (memG.mp hk).1
      have p : Path ok U (U ∪ V.erase k) := by
        apply boxPath sq hu
        intro j hj
        by_contra hj'
        have hmem : j ∈ guards ok U V := memG.mpr ⟨(Finset.mem_erase.mp hj).2, hj'⟩
        exact (Finset.mem_erase.mp hj).1 (Finset.card_le_one.mp hs j hmem k hk)
      have eq : insert k (U ∪ V.erase k) = U ∪ V := by
        ext t
        by_cases e : t = k
        · subst t; simp [pk]
        · simp [e]
      rw [← eq] at hv ⊢
      exact .step p k hv
    · exact zero hu (by simpa only [Finset.not_nonempty_iff_eq_empty.mp hn,
          Finset.card_empty])
  refine ⟨one hx endok (by omega), ?_⟩
  rw [Finset.union_comm] at endok ⊢
  exact one hy endok (by omega)

def Rigid (G : R → R → ℕ) (a : ℕ) (S : Finset R) : Prop :=
  ∃ H ⊆ S, H.card ≤ a ∧
    ∀ j ∈ S, j ∉ H → ∀ i ∈ S, i ≠ j → 1 ≤ G i j

def Splits (G : R → R → ℕ) (S : Finset R) : Prop :=
  ∃ A B C : Finset R, A ∪ B ∪ C = S ∧
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    C.card ≤ 1 ∧ ∀ i ∈ A, ∀ j ∈ B, 2 ≤ G i j + G j i

def AddCap (ok : Finset I → Prop) (a : ℕ) : Prop :=
  ∀ D U : Finset I, ¬ ok D → (∀ k ∈ U, k ∉ D ∧ ok (insert k D)) → U.card ≤ a

private theorem resolve (sq : Square ok) (ur : UniqueRepair ok) (empty : ¬ ok ∅)
    (W : R → Finset I) (S : Finset R) (a : ℕ) (cap : AddCap ok a)
    (alive : ∀ i ∈ S, ok (W i))
    (apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (W i) (W j)) :
    let G := fun i j => (guards ok (W i) (W j)).card
    Rigid G a S ∨ Splits G S := by
  classical
  let G := fun i j => (guards ok (W i) (W j)).card
  change Rigid G a S ∨ Splits G S
  by_cases hs : Splits G S
  · exact Or.inr hs
  left
  have join (C T : Finset R) (e : T ∪ C = S) (d : Disjoint T C) (hc : C.card ≤ 1) :
      ∀ i ∈ T, Path ok (W i) (T.biUnion W) := by
    have incl : T ⊆ S := fun i hi => e ▸ Finset.mem_union_left C hi
    apply reachCuts sq W T (fun i hi => alive i (incl hi))
    intro A B ab na nb dab
    have da : Disjoint A C := d.mono_left (fun i hi => ab ▸ Finset.mem_union_left B hi)
    have db : Disjoint B C := d.mono_left (fun i hi => ab ▸ Finset.mem_union_right A hi)
    have weak : ∃ i ∈ A, ∃ j ∈ B, G i j + G j i < 2 := by
      by_contra! heavy
      exact hs ⟨A, B, C, by rw [ab, e], na, nb, dab, da, db, hc, heavy⟩
    obtain ⟨i, hi, j, hj, h⟩ := weak
    exact ⟨i, hi, j, hj, meetPath sq
      (alive i (incl (ab ▸ Finset.mem_union_left B hi)))
      (alive j (incl (ab ▸ Finset.mem_union_right A hj))) h⟩
  have full := join ∅ S (by simp) (by simp) (by simp)
  have omit (l : R) (hl : l ∈ S) : ∀ i ∈ S.erase l,
      Path ok (W i) ((S.erase l).biUnion W) := by
    apply join {l}
    · ext u
      by_cases eq : u = l
      · subst u; simp [hl]
      · simp [eq]
    · exact Finset.disjoint_left.mpr fun u hu hc =>
        (Finset.mem_erase.mp hu).1 (Finset.mem_singleton.mp hc)
    · simp
  have omSub (l : R) : (S.erase l).biUnion W ⊆ S.biUnion W := by
    intro k hk
    obtain ⟨j, hj, hjk⟩ := Finset.mem_biUnion.mp hk
    exact Finset.mem_biUnion.mpr ⟨j, (Finset.mem_erase.mp hj).2, hjk⟩
  have outside (l : R) (hl : l ∈ S) {k : I} (hk : k ∈ W l) :
      k ∉ (S.erase l).biUnion W := by
    intro h
    obtain ⟨v, hv, hkv⟩ := Finset.mem_biUnion.mp h
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hv
    exact Finset.disjoint_left.mp (apart v mem l hl ne) hkv hk
  have propagate (j : R) (hj : j ∈ S) (k : I) (hkj : k ∈ W j)
      (i : R) (hi : i ∈ S) (nij : i ≠ j) (lock : ¬ ok (insert k (W i))) :
      ∀ v ∈ S, v ≠ j → ¬ ok (insert k (W v)) := by
    have hkE : k ∈ S.biUnion W := Finset.mem_biUnion.mpr ⟨j, hj, hkj⟩
    obtain ⟨t, ht, nti, ntk, must⟩ :=
      mandatory sq ur (W i) (S.biUnion W) k (sub (full i hi)) (alive i hi) lock
        ⟨_, Finset.Subset.rfl, hkE, full i hi⟩
    obtain ⟨l, hl, htl⟩ := Finset.mem_biUnion.mp ht
    have el : l = j := by
      by_contra nl
      have ni : i ≠ l := by rintro rfl; exact nti htl
      have pk := omit l hl i (Finset.mem_erase.mpr ⟨ni, hi⟩)
      exact outside l hl htl (must _ (omSub l)
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨Ne.symm nl, hj⟩, hkj⟩) pk)
    subst l
    intro v hv nv unlock
    have pv := omit j hj v (Finset.mem_erase.mpr ⟨nv, hv⟩)
    have pi := omit j hj i (Finset.mem_erase.mpr ⟨nij, hi⟩)
    have pk := Path.step pi k (good (liftP sq pv k unlock))
    have ht' := must _ (ins_sub hkE (omSub j)) (Finset.mem_insert_self _ _) pk
    exact (Finset.mem_insert.mp ht').elim ntk (outside j hj htl)
  let H := S.filter fun j => ∀ i ∈ S, i ≠ j → ∀ k ∈ W j, ok (insert k (W i))
  have memH (j : R) : j ∈ H ↔ j ∈ S ∧
      ∀ i ∈ S, i ≠ j → ∀ k ∈ W j, ok (insert k (W i)) := Finset.mem_filter
  refine ⟨H, fun j hj => ((memH j).mp hj).1, ?_, ?_⟩
  · let E := H.biUnion W
    let pool := E.powerset.filter fun D => ¬ ok D
    have mpool (D : Finset I) : D ∈ pool ↔ D ⊆ E ∧ ¬ ok D := by
      simp only [pool, Finset.mem_filter, Finset.mem_powerset]
    obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image pool (fun u : Finset I => u.card)
      ⟨∅, (mpool _).mpr ⟨Finset.empty_subset _, empty⟩⟩
    obtain ⟨dE, bad⟩ := (mpool D).mp hD
    have hit (k : I) (hk : k ∈ E) (nk : k ∉ D) : ok (insert k D) := by
      by_contra hn
      have b := hmax _ ((mpool _).mpr ⟨ins_sub hk dE, hn⟩)
      rw [Finset.card_insert_of_notMem nk] at b
      omega
    have miss (j : R) (hj : j ∈ H) : (W j \ D).Nonempty := by
      by_contra! hn
      have contained : W j ⊆ D := by
        intro k hk
        by_contra nd
        have hn' : ¬ (W j \ D).Nonempty := by simpa using hn
        exact hn' ⟨k, Finset.mem_sdiff.mpr ⟨hk, nd⟩⟩
      have hjS := ((memH j).mp hj).1
      have p := boxPath sq (alive j hjS) D (by
        intro k hk
        obtain ⟨l, hl, hk'⟩ := Finset.mem_biUnion.mp (dE hk)
        by_cases e : j = l
        · subst l
          simpa only [Finset.insert_eq_of_mem hk'] using alive j hjS
        · exact ((memH l).mp hl).2 j hjS e k hk')
      exact bad (by simpa only [Finset.union_eq_right.mpr contained] using good p)
    have dis : (H : Set R).PairwiseDisjoint (fun j => W j \ D) := by
      intro i hi j hj ne
      exact (apart i ((memH i).mp hi).1 j ((memH j).mp hj).1 ne).mono
        (Finset.sdiff_subset) (Finset.sdiff_subset)
    calc
      H.card = ∑ _j ∈ H, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ H, (W j \ D).card := Finset.sum_le_sum fun j hj =>
        Finset.card_pos.mpr (miss j hj)
      _ = (H.biUnion fun j => W j \ D).card := (Finset.card_biUnion dis).symm
      _ ≤ a := by
        apply cap D _ bad
        intro k hk
        obtain ⟨j, hj, hk⟩ := Finset.mem_biUnion.mp hk
        obtain ⟨hw, nd⟩ := Finset.mem_sdiff.mp hk
        exact ⟨nd, hit k (Finset.mem_biUnion.mpr ⟨j, hj, hw⟩) nd⟩
  · intro j hj nH i hi ne
    have hn : ¬ ∀ v ∈ S, v ≠ j → ∀ k ∈ W j, ok (insert k (W v)) :=
      fun h => nH ((memH j).mpr ⟨hj, h⟩)
    push_neg at hn
    obtain ⟨v, hv, nv, k, hk, lock⟩ := hn
    exact Finset.card_pos.mpr
      ⟨k, memG.mpr ⟨hk, propagate j hj k hk v hv nv lock i hi ne⟩⟩

/-- Boolean-cube side of the counting argument: the *same* guard matrix
resolves every induced family and respects the actual endpoint budget. -/
theorem hereditary_guard_matrix (sq : Square ok) (ur : UniqueRepair ok)
    (empty : ¬ ok ∅) (W : R → Finset I) (F : Finset R) (a g : ℕ)
    (cap : AddCap ok a) (alive : ∀ i ∈ F, ok (W i))
    (apart : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (W i) (W j))
    (budget : ∀ i ∈ F, (guards ok (W i) (F.biUnion W)).card ≤ g) :
    ∃ G : R → R → ℕ, (∀ i ∈ F, ∑ j ∈ F.erase i, G i j ≤ g) ∧
      ∀ S ⊆ F, S.Nonempty → Rigid G a S ∨ Splits G S := by
  classical
  refine ⟨fun i j => (guards ok (W i) (W j)).card, ?_, ?_⟩
  · intro i hi
    let V := fun j => guards ok (W i) (W j)
    have vs (j : R) : V j ⊆ W j := fun k hk => (memG.mp hk).1
    have dis : (↑(F.erase i) : Set R).PairwiseDisjoint V := by
      intro j hj l hl ne
      exact (apart j (Finset.mem_erase.mp hj).2 l (Finset.mem_erase.mp hl).2 ne).mono
        (vs j) (vs l)
    calc
      _ = ((F.erase i).biUnion V).card := (Finset.card_biUnion dis).symm
      _ ≤ (guards ok (W i) (F.biUnion W)).card := by
        apply Finset.card_le_card
        intro k hk
        obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hk
        obtain ⟨hw, lock⟩ := memG.mp h
        exact memG.mpr ⟨Finset.mem_biUnion.mpr ⟨j, (Finset.mem_erase.mp hj).2, hw⟩, lock⟩
      _ ≤ g := budget i hi
  · intro S hS _
    exact resolve sq ur empty W S a cap (fun i hi => alive i (hS hi))
      (fun i hi j hj => apart i (hS hi) j (hS hj))

end GuardPacking
```
