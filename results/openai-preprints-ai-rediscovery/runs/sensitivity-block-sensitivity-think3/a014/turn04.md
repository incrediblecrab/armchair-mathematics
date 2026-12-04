```lean
namespace GuardSeparatorCount

variable {R : Type} [DecidableEq R]

def Rigid (G : R → R → ℕ) (a : ℕ) (S : Finset R) : Prop :=
  ∃ H ⊆ S, H.card ≤ a ∧
    ∀ j ∈ S, j ∉ H → ∀ i ∈ S, i ≠ j → 1 ≤ G i j

def Splits (G : R → R → ℕ) (S : Finset R) : Prop :=
  ∃ A B C : Finset R, A ∪ B ∪ C = S ∧
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    C.card ≤ 1 ∧ ∀ i ∈ A, ∀ j ∈ B, 2 ≤ G i j + G j i

private def debt (G : R → R → ℕ) (i j : R) : ℤ :=
  if i = j then 0 else 1 - (G i j : ℤ)

private def rect (G : R → R → ℕ) (S T : Finset R) : ℤ :=
  ∑ i ∈ S, ∑ j ∈ T, debt G i j

private theorem line_formula (S : Finset R) {p : R} (hp : p ∈ S) (w : R → ℕ) :
    (∑ i ∈ S, if i = p then (0 : ℤ) else 1 - (w i : ℤ)) =
      (S.card : ℤ) - 1 - ∑ i ∈ S.erase p, (w i : ℤ) := by
  have hn : 0 < S.card := Finset.card_pos.mpr ⟨p, hp⟩
  have he := Finset.card_erase_of_mem hp
  have hc : ((S.erase p).card : ℤ) = (S.card : ℤ) - 1 := by omega
  calc
    _ = (∑ i ∈ S.erase p, if i = p then (0 : ℤ) else 1 - (w i : ℤ)) +
          (if p = p then (0 : ℤ) else 1 - (w p : ℤ)) :=
      (Finset.sum_erase_add S _ hp).symm
    _ = ∑ i ∈ S.erase p, ((1 : ℤ) - (w i : ℤ)) := by
      rw [if_pos rfl, add_zero]
      exact Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_erase.mp hi).1
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hc]

private theorem rigid_debt (G : R → R → ℕ) (a : ℕ) (S : Finset R)
    (hn : S.Nonempty) (hr : Rigid G a S) :
    rect G S S ≤ (a : ℤ) * ((S.card : ℤ) - 1) := by
  obtain ⟨H, hHS, hsize, hall⟩ := hr
  have hp := Finset.card_pos.mpr hn
  have col (j : R) (hj : j ∈ S) :
      (∑ i ∈ S, debt G i j) ≤ if j ∈ H then (S.card : ℤ) - 1 else 0 := by
    by_cases h : j ∈ H
    · rw [if_pos h]
      unfold debt
      rw [line_formula S hj (fun i => G i j)]
      exact sub_le_self _ (Finset.sum_nonneg fun _ _ => by positivity)
    · rw [if_neg h]
      apply Finset.sum_nonpos
      intro i hi
      by_cases e : i = j
      · simp [debt, e]
      · have hb := hall j hj h i hi e
        simp only [debt, if_neg e]
        omega
  have hfilter : (S.filter fun j => j ∈ H) = H := by
    ext j
    exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hHS h, h⟩⟩
  unfold rect
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ S, (if j ∈ H then (S.card : ℤ) - 1 else 0) :=
      Finset.sum_le_sum col
    _ = (H.card : ℤ) * ((S.card : ℤ) - 1) := by
      rw [← Finset.sum_filter, hfilter]
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by omega)

private theorem left_add (G : R → R → ℕ) {A B : Finset R}
    (h : Disjoint A B) (T : Finset R) :
    rect G (A ∪ B) T = rect G A T + rect G B T := by
  simp only [rect, Finset.sum_union h]

private theorem right_add (G : R → R → ℕ) {A B : Finset R}
    (h : Disjoint A B) (T : Finset R) :
    rect G T (A ∪ B) = rect G T A + rect G T B := by
  simp only [rect, Finset.sum_union h, Finset.sum_add_distrib]

private theorem split_debt (G : R → R → ℕ) (A B C : Finset R)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hc : C.card ≤ 1) (cross : ∀ i ∈ A, ∀ j ∈ B, 2 ≤ G i j + G j i) :
    rect G (A ∪ B ∪ C) (A ∪ B ∪ C) ≤
      rect G (A ∪ C) (A ∪ C) + rect G (B ∪ C) (B ∪ C) := by
  have habc : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hac, hbc⟩
  have zero : rect G C C = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have e : i = j := Finset.card_le_one.mp hc i hi j hj
    simp [debt, e]
  have hx : rect G A B + rect G B A ≤ 0 := by
    unfold rect
    have swap : (∑ j ∈ B, ∑ i ∈ A, debt G j i) =
        ∑ i ∈ A, ∑ j ∈ B, debt G j i := by rw [Finset.sum_comm]
    rw [swap, ← Finset.sum_add_distrib]
    apply Finset.sum_nonpos
    intro i hi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_nonpos
    intro j hj
    have ne : i ≠ j := by
      rintro rfl
      exact Finset.disjoint_left.mp hab hi hj
    have h := cross i hi j hj
    simp only [debt, if_neg ne, if_neg ne.symm]
    omega
  simp only [left_add G habc, left_add G hab, left_add G hac, left_add G hbc,
    right_add G habc, right_add G hab, right_add G hac, right_add G hbc, zero]
  linarith only [hx]

private theorem hereditary_debt (G : R → R → ℕ) (a : ℕ) (F : Finset R)
    (hn : F.Nonempty)
    (resolve : ∀ S ⊆ F, S.Nonempty → Rigid G a S ∨ Splits G S) :
    rect G F F ≤ (a : ℤ) * ((F.card : ℤ) - 1) := by
  have aux : ∀ k : ℕ, ∀ S : Finset R, S.card = k → S ⊆ F → S.Nonempty →
      rect G S S ≤ (a : ℤ) * ((S.card : ℤ) - 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hk hSF hS
      rcases resolve S hSF hS with hr | hs
      · exact rigid_debt G a S hS hr
      obtain ⟨A, B, C, e, na, nb, hab, hac, hbc, hc, cross⟩ := hs
      subst S
      have habc : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hac, hbc⟩
      have cA := Finset.card_union_of_disjoint hac
      have cB := Finset.card_union_of_disjoint hbc
      have cAB := Finset.card_union_of_disjoint hab
      have cAll := Finset.card_union_of_disjoint habc
      have pa := Finset.card_pos.mpr na
      have pb := Finset.card_pos.mpr nb
      have subA : A ∪ C ⊆ A ∪ B ∪ C := by
        intro i hi
        simp only [Finset.mem_union] at hi ⊢
        tauto
      have subB : B ∪ C ⊆ A ∪ B ∪ C := by
        intro i hi
        simp only [Finset.mem_union] at hi ⊢
        tauto
      have bA := ih (A ∪ C).card (by omega) (A ∪ C) rfl
        (subA.trans hSF) (Finset.card_pos.mp (by omega))
      have bB := ih (B ∪ C).card (by omega) (B ∪ C) rfl
        (subB.trans hSF) (Finset.card_pos.mp (by omega))
      have sizes :
          (((A ∪ C).card : ℤ) - 1) + (((B ∪ C).card : ℤ) - 1) ≤
            ((A ∪ B ∪ C).card : ℤ) - 1 := by omega
      calc
        _ ≤ _ := split_debt G A B C hab hac hbc hc cross
        _ ≤ _ := add_le_add bA bB
        _ ≤ _ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left sizes (by positivity)
  exact aux _ F rfl Finset.Subset.rfl hn

theorem separator_guard_bound (G : R → R → ℕ) (F : Finset R) (a g : ℕ)
    (ha : 0 < a) (capacity : ∀ i ∈ F, ∑ j ∈ F.erase i, G i j ≤ g)
    (resolve : ∀ S ⊆ F, S.Nonempty → Rigid G a S ∨ Splits G S) :
    F.card ≤ a + g := by
  by_contra! bad
  have hp : 0 < F.card := by omega
  have upper := hereditary_debt G a F (Finset.card_pos.mp hp) resolve
  have row (i : R) (hi : i ∈ F) :
      (F.card : ℤ) - 1 - g ≤ ∑ j ∈ F, debt G i j := by
    have cap : (∑ j ∈ F.erase i, (G i j : ℤ)) ≤ (g : ℤ) := by
      exact_mod_cast capacity i hi
    calc
      _ ≤ (F.card : ℤ) - 1 - ∑ j ∈ F.erase i, (G i j : ℤ) := by omega
      _ = ∑ j ∈ F, if j = i then (0 : ℤ) else 1 - (G i j : ℤ) :=
        (line_formula F hi (G i)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases e : i = j
        · subst j; simp [debt]
        · simp only [debt, if_neg e, if_neg (Ne.symm e)]
  have lower : (F.card : ℤ) * ((F.card : ℤ) - 1 - g) ≤ rect G F F := by
    calc
      _ = ∑ _i ∈ F, ((F.card : ℤ) - 1 - g) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum row
  have hm := mul_le_mul_of_nonneg_right
    (show (g : ℤ) + 1 ≤ (F.card : ℤ) - a by omega)
    (show (0 : ℤ) ≤ (F.card : ℤ) - 1 by omega)
  have hg : (g : ℤ) + 1 ≤ (F.card : ℤ) - 1 := by omega
  nlinarith only [lower, upper, hm, hg]

end GuardSeparatorCount

namespace GuardPacking

open GuardSeparatorCount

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
    · exact zero hu (by simp only [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty])
  refine ⟨one hx endok (by omega), ?_⟩
  rw [Finset.union_comm] at endok ⊢
  exact one hy endok (by omega)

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
  have omitRow (l : R) (hl : l ∈ S) : ∀ i ∈ S.erase l,
      Path ok (W i) ((S.erase l).biUnion W) := by
    apply join {l} (S.erase l)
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
      have pk := omitRow l hl i (Finset.mem_erase.mpr ⟨ni, hi⟩)
      exact outside l hl htl (must _ (omSub l)
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨Ne.symm nl, hj⟩, hkj⟩) pk)
    subst l
    intro v hv nv unlock
    have pv := omitRow j hj v (Finset.mem_erase.mpr ⟨nv, hv⟩)
    have pi := omitRow j hj i (Finset.mem_erase.mpr ⟨nij, hi⟩)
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
      by_contra hn
      have contained : W j ⊆ D := by
        intro k hk
        by_contra nd
        exact hn ⟨k, Finset.mem_sdiff.mpr ⟨hk, nd⟩⟩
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
        (fun _ hk => (Finset.mem_sdiff.mp hk).1) (fun _ hk => (Finset.mem_sdiff.mp hk).1)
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

theorem structured_packing_bound (sq : Square ok) (ur : UniqueRepair ok)
    (empty : ¬ ok ∅) (W : R → Finset I) (F : Finset R) (a g : ℕ) (ha : 0 < a)
    (cap : AddCap ok a) (alive : ∀ i ∈ F, ok (W i))
    (apart : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (W i) (W j))
    (budget : ∀ i ∈ F, (guards ok (W i) (F.biUnion W)).card ≤ g) :
    F.card ≤ a + g := by
  classical
  apply separator_guard_bound (fun i j => (guards ok (W i) (W j)).card) F a g ha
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

def RejectBudget (ok : Finset I → Prop) (s : ℕ) : Prop :=
  ∀ X A D : Finset I, ¬ ok X →
    (∀ i ∈ A, i ∉ X ∧ ok (insert i X)) →
    (∀ i ∈ D, i ∈ X ∧ ok (X.erase i)) →
    A.card + (s - 1) * D.card ≤ s

def AcceptBudget (ok : Finset I → Prop) (s : ℕ) : Prop :=
  ∀ X A D : Finset I, ok X →
    (∀ i ∈ A, i ∉ X ∧ ¬ ok (insert i X)) →
    (∀ i ∈ D, i ∈ X ∧ ¬ ok (X.erase i)) →
    A.card + (s - 1) * D.card ≤ s * (s - 1)

private theorem undoInsert {i : I} {T : Finset I} (hi : i ∉ T) :
    (insert i T).erase i = T := by
  ext u
  by_cases e : u = i
  · subst u; simp [hi]
  · simp [e]

private theorem twoCard {i j : I} (e : i ≠ j) : ({i, j} : Finset I).card = 2 := by
  rw [Finset.card_insert_of_notMem (show i ∉ ({j} : Finset I) by simpa using e),
    Finset.card_singleton]

theorem structure_of_reject_budget {s : ℕ} (hs : 3 ≤ s) (rb : RejectBudget ok s) :
    Square ok ∧ UniqueRepair ok := by
  classical
  constructor
  · intro X i j hx hi hj
    by_cases ei : i ∈ X
    · simpa only [Finset.insert_eq_of_mem ei] using hj
    by_cases ej : j ∈ X
    · have hji : j ∈ insert i X := Finset.mem_insert_of_mem ej
      simpa only [Finset.insert_eq_of_mem hji] using hi
    by_cases e : i = j
    · subst j; simpa using hi
    let Y := insert j (insert i X)
    have ni : i ∉ insert j X := by simp [e, ei]
    have nj : j ∉ insert i X := by simp [Ne.symm e, ej]
    have di : Y.erase i = insert j X := by
      change (insert j (insert i X)).erase i = insert j X
      rw [Finset.insert_comm j i X, undoInsert ni]
    have dj : Y.erase j = insert i X := undoInsert nj
    by_contra bad
    have hd : ∀ t ∈ ({i,j} : Finset I), t ∈ Y ∧ ok (Y.erase t) := by
      intro t ht
      rcases Finset.mem_insert.mp ht with eq | ht
      · subst t
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self i X), by simpa only [di] using hj⟩
      · have eq := Finset.mem_singleton.mp ht
        subst t
        exact ⟨Finset.mem_insert_self _ _, by simpa only [dj] using hi⟩
    have h := rb Y ∅ {i,j} bad (by simp) hd
    rw [twoCard e, Finset.card_empty, Nat.zero_add] at h
    omega
  · intro X k hx bad i j hi hj
    have nk : k ∉ X := fun h => bad (by simpa only [Finset.insert_eq_of_mem h] using hx)
    let Y := insert k X
    have fresh {u : I} (h : ok (insert u Y)) : u ∉ Y := by
      intro hu
      exact bad (by simpa only [Finset.insert_eq_of_mem hu] using h)
    by_contra e
    have ha : ∀ t ∈ ({i,j} : Finset I), t ∉ Y ∧ ok (insert t Y) := by
      intro t ht
      rcases Finset.mem_insert.mp ht with eq | ht
      · subst t; exact ⟨fresh hi, hi⟩
      · have eq := Finset.mem_singleton.mp ht
        subst t; exact ⟨fresh hj, hj⟩
    have hd : ∀ t ∈ ({k} : Finset I), t ∈ Y ∧ ok (Y.erase t) := by
      intro t ht
      have eq := Finset.mem_singleton.mp ht
      subst t
      exact ⟨Finset.mem_insert_self _ _, by simpa only [Y, undoInsert nk] using hx⟩
    have h := rb Y {i,j} {k} bad ha hd
    rw [twoCard e, Finset.card_singleton, Nat.mul_one] at h
    omega

theorem priced_packing {s : ℕ} (hs : 3 ≤ s) (base : ¬ ok ∅)
    (rb : RejectBudget ok s) (ab : AcceptBudget ok s)
    (W : R → Finset I) (F : Finset R) (alive : ∀ j ∈ F, ok (W j))
    (apart : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (W i) (W j)) :
    F.card ≤ s + (s - 1)^2 := by
  classical
  have shrink (j : R) (hj : j ∈ F) :
      ∃ U ⊆ W j, ok U ∧ ∃ k ∈ U, ¬ ok (U.erase k) := by
    let pool := (W j).powerset.filter ok
    have pm (U : Finset I) : U ∈ pool ↔ U ⊆ W j ∧ ok U := by
      simp only [pool, Finset.mem_filter, Finset.mem_powerset]
    obtain ⟨U, hu, low⟩ := Finset.exists_min_image pool (fun T : Finset I => T.card)
      ⟨W j, (pm _).mpr ⟨Finset.Subset.rfl, alive j hj⟩⟩
    obtain ⟨hsub, hU⟩ := (pm U).mp hu
    have hn : U.Nonempty := by
      by_contra hem
      exact base (by simpa only [Finset.not_nonempty_iff_eq_empty.mp hem] using hU)
    obtain ⟨k, hk⟩ := hn
    refine ⟨U, hsub, hU, k, hk, ?_⟩
    intro hok
    have hh := low (U.erase k) ((pm _).mpr ⟨(Finset.erase_subset _ _).trans hsub, hok⟩)
    have he := Finset.card_erase_of_mem hk
    have hp := Finset.card_pos.mpr (show U.Nonempty from ⟨k, hk⟩)
    change U.card ≤ (U.erase k).card at hh
    omega
  let V (j : R) := if h : j ∈ F then (shrink j h).choose else ∅
  have spec (j : R) (hj : j ∈ F) :
      V j ⊆ W j ∧ ok (V j) ∧ ∃ k ∈ V j, ¬ ok ((V j).erase k) := by
    simpa only [V, dif_pos hj] using (shrink j hj).choose_spec
  obtain ⟨sq, ur⟩ := structure_of_reject_budget hs rb
  apply structured_packing_bound sq ur base V F s ((s-1)^2) (by omega)
  · intro X A hx hA
    simpa using rb X A ∅ hx hA (by simp)
  · exact fun j hj => (spec j hj).2.1
  · intro i hi j hj ne
    exact (apart i hi j hj ne).mono (spec i hi).1 (spec j hj).1
  · intro j hj
    obtain ⟨_, vOk, k, hk, del⟩ := spec j hj
    let A := guards ok (V j) (F.biUnion V)
    have ha : ∀ i ∈ A, i ∉ V j ∧ ¬ ok (insert i (V j)) := by
      intro i hi
      have lock : ¬ ok (insert i (V j)) := (memG.mp hi).2
      exact ⟨fun h => lock (by simpa only [Finset.insert_eq_of_mem h] using vOk), lock⟩
    have hd : ∀ i ∈ ({k} : Finset I), i ∈ V j ∧ ¬ ok ((V j).erase i) := by
      intro i hi
      have e := Finset.mem_singleton.mp hi
      subst i
      exact ⟨hk, del⟩
    have h := ab (V j) A {k} vOk ha hd
    have e : s * (s-1) = (s-1)^2 + (s-1) := by
      calc
        s * (s-1) = ((s-1)+1) * (s-1) :=
          congrArg (fun z : ℕ => z * (s-1)) (show s = (s-1)+1 by omega)
        _ = _ := by ring
    rw [Finset.card_singleton, Nat.mul_one, e] at h
    change A.card ≤ (s-1)^2
    omega

/-- At side ratio `s-1`, the bound applies to the actual block sensitivity at
the chosen base, without a width restriction or a symmetry hypothesis. -/
theorem priced_blockSensitivityAt [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    {s : ℕ} (hs : 3 ≤ s)
    (rb : RejectBudget (fun D => f (flip x D) ≠ f x) s)
    (ab : AcceptBudget (fun D => f (flip x D) ≠ f x) s) :
    blockSensitivityAt f x ≤ s + (s - 1)^2 := by
  classical
  have e : flip x ∅ = x := by
    funext i
    simp [flip]
  have base : ¬ (fun D => f (flip x D) ≠ f x) ∅ := fun h => h (congrArg f e)
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro F _
  split_ifs with h
  · exact priced_packing hs base rb ab (fun A : Finset I => A) F
      (fun A hA => (h.2 A hA).2) h.1
  · exact Nat.zero_le _

end GuardPacking
```
