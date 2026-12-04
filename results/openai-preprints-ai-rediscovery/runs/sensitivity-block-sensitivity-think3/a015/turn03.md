```lean
namespace QuietCorner

private theorem rejected_cone {I : Type} [DecidableEq I]
    (g : Finset I → Bool) (U A B C : Finset I) (t : I)
    (hA : A ⊆ U) (hB : B ⊆ U) (hC : C ⊆ U) (ht : t ∈ C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (origin : g ∅ = false)
    (up : ∀ X ⊆ U, g X = false →
      ((U \ X).filter fun i => g (insert i X) = true).card ≤ 2) :
    ∃ X ⊆ U, g X = false ∧ ((A ⊆ X ∧ t ∉ X) ∨ B ⊆ X ∨ C ⊆ X) := by
  classical
  let pool := (U.erase t).powerset.filter fun X => g X = false
  have empty : (∅ : Finset I) ∈ pool :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), origin⟩
  obtain ⟨X, hx, top⟩ := pool.exists_max_image Finset.card ⟨_, empty⟩
  have hXe : X ⊆ U.erase t := Finset.mem_powerset.mp (Finset.mem_filter.mp hx).1
  have hX : X ⊆ U := hXe.trans (Finset.erase_subset _ _)
  have nt : t ∉ X := fun h => Finset.notMem_erase t U (hXe h)
  have col : g X = false := (Finset.mem_filter.mp hx).2
  have step (i : I) (hi : i ∈ U) (hit : i ≠ t) (hn : i ∉ X) :
      g (insert i X) = true := by
    cases he : g (insert i X) with
    | true => rfl
    | false =>
      have mem : insert i X ∈ pool := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
          ⟨Finset.mem_erase.mpr ⟨hit, hi⟩, hXe⟩), he⟩
      have lim := top _ mem
      rw [Finset.card_insert_of_notMem hn] at lim
      omega
  by_cases aok : A ⊆ X
  · exact ⟨X, hX, col, Or.inl ⟨aok, nt⟩⟩
  by_cases bok : B ⊆ X
  · exact ⟨X, hX, col, Or.inr (Or.inl bok)⟩
  have missing (S : Finset I) (h : ¬ S ⊆ X) : ∃ i ∈ S, i ∉ X := by
    by_contra! no
    exact h (fun i hi => no i hi)
  obtain ⟨a, ha, na⟩ := missing A aok
  obtain ⟨b, hb, nb⟩ := missing B bok
  have hab : a ≠ b := fun e => Finset.disjoint_left.mp ab ha (e ▸ hb)
  have at' : a ≠ t := fun e => Finset.disjoint_left.mp ac ha (e ▸ ht)
  have bt' : b ≠ t := fun e => Finset.disjoint_left.mp bc hb (e ▸ ht)
  let V := (U \ X).filter fun i => g (insert i X) = true
  have va : a ∈ V := Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hA ha, na⟩, step a (hA ha) at' na⟩
  have vb : b ∈ V := Finset.mem_filter.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hB hb, nb⟩, step b (hB hb) bt' nb⟩
  have third (k : I) (hk : k ∈ C) (nk : k ∉ X)
      (yes : g (insert k X) = true) : False := by
    have hak : a ≠ k := fun e => Finset.disjoint_left.mp ac ha (e ▸ hk)
    have hbk : b ≠ k := fun e => Finset.disjoint_left.mp bc hb (e ▸ hk)
    have vk : k ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hC hk, nk⟩, yes⟩
    have sub : ({a,b,k} : Finset I) ⊆ V :=
      Finset.insert_subset_iff.mpr ⟨va, Finset.insert_subset_iff.mpr
        ⟨vb, Finset.singleton_subset_iff.mpr vk⟩⟩
    have low := Finset.card_le_card sub
    have three : ({a,b,k} : Finset I).card = 3 := by simp [hab, hak, hbk]
    have high : V.card ≤ 2 := up X hX col
    omega
  have filled : C ⊆ insert t X := by
    intro k hk
    by_cases eq : k = t
    · simp [eq]
    by_cases mem : k ∈ X
    · exact Finset.mem_insert_of_mem mem
    exact (third k hk mem (step k (hC hk) eq mem)).elim
  have last : g (insert t X) = false := by
    cases he : g (insert t X) with
    | false => rfl
    | true => exact (third t ht nt he).elim
  exact ⟨insert t X, Finset.insert_subset_iff.mpr ⟨hC ht, hX⟩,
    last, Or.inr (Or.inr filled)⟩

private theorem minimal_hole {I : Type} [DecidableEq I]
    (g : Finset I → Bool) (U R X : Finset I) (hRX : R ⊆ X) (hX : X ⊆ U)
    (root : g R = true) (hole : g X = false)
    (one : ∀ i ∈ X \ R, g (insert i R) = true)
    (down : ∀ Y ⊆ U, g Y = false →
      (Y.filter fun i => g (Y.erase i) = true).card ≤ 2) :
    ∃ E ⊆ X \ R, E.card = 2 ∧ g (R ∪ E) = false := by
  classical
  let bad := (X \ R).powerset.filter fun E => g (R ∪ E) = false
  have full : R ∪ (X \ R) = X := by
    ext i
    by_cases hr : i ∈ R
    · simp [hr, hRX hr]
    · simp [hr]
  have start : X \ R ∈ bad := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
    change g (R ∪ (X \ R)) = false
    rw [full]
    exact hole
  obtain ⟨E, hE, bot⟩ := bad.exists_min_image Finset.card ⟨_, start⟩
  have sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
  have col : g (R ∪ E) = false := (Finset.mem_filter.mp hE).2
  have inside : R ∪ E ⊆ U := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact hX (hRX h)
    · exact hX (Finset.mem_sdiff.mp (sub h)).1
  have critical : E ⊆ (R ∪ E).filter fun i => g ((R ∪ E).erase i) = true := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hi, ?_⟩
    have ni := (Finset.mem_sdiff.mp (sub hi)).2
    have erase : (R ∪ E).erase i = R ∪ (E.erase i) := by
      ext j
      by_cases hj : j = i
      · subst j; simp [ni]
      · simp [hj]
    rw [erase]
    cases he : g (R ∪ E.erase i) with
    | true => rfl
    | false =>
      have mem : E.erase i ∈ bad := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans sub), he⟩
      have low := bot _ mem
      have size := Finset.card_erase_add_one hi
      omega
  have high := (Finset.card_le_card critical).trans (down _ inside col)
  have low : 2 ≤ E.card := by
    by_contra! small
    by_cases empty : E = ∅
    · simp [empty, root] at col
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have erased : E.erase i = ∅ := Finset.card_eq_zero.mp (by
      have := Finset.card_erase_add_one hi
      omega)
    have singleton : E = {i} := by
      calc E = insert i (E.erase i) := (Finset.insert_erase hi).symm
           _ = {i} := by simp [erased]
    have eq : R ∪ E = insert i R := by simp [singleton]
    simp [eq, one i (sub hi)] at col
  exact ⟨E, sub, by omega, col⟩

theorem quiet_forces_endpoint_square {I : Type} [DecidableEq I]
    (g : Finset I → Bool) (U A B C : Finset I) (t : I)
    (hA : A ⊆ U) (hB : B ⊆ U) (hC : C ⊆ U) (ht : t ∈ C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (origin : g ∅ = false) (ca : g A = true) (cb : g B = true) (cc : g C = true)
    (oneA : ∀ i ∈ U \ A, i ≠ t → g (insert i A) = true)
    (oneB : ∀ i ∈ U \ B, g (insert i B) = true)
    (oneC : ∀ i ∈ U \ C, g (insert i C) = true)
    (up : ∀ X ⊆ U, g X = false →
      ((U \ X).filter fun i => g (insert i X) = true).card ≤ 2)
    (down : ∀ X ⊆ U, g X = false →
      (X.filter fun i => g (X.erase i) = true).card ≤ 2) :
    ∃ R : Finset I, (R = A ∨ R = B ∨ R = C) ∧
      ∃ E ⊆ U \ R, E.card = 2 ∧ g (R ∪ E) = false ∧
        ∀ i ∈ E, g (insert i R) = true := by
  obtain ⟨X, hX, col, which⟩ :=
    rejected_cone g U A B C t hA hB hC ht ab ac bc origin up
  have liftSub (R : Finset I) : X \ R ⊆ U \ R := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨hX (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩
  suffices pick : ∃ R : Finset I, (R = A ∨ R = B ∨ R = C) ∧
      R ⊆ X ∧ g R = true ∧ ∀ i ∈ X \ R, g (insert i R) = true by
    obtain ⟨R, row, sub, root, one⟩ := pick
    obtain ⟨E, hE, size, bad⟩ := minimal_hole g U R X sub hX root col one down
    exact ⟨R, row, E, hE.trans (liftSub R), size, bad, fun i hi => one i (hE hi)⟩
  rcases which with ⟨sub, nt⟩ | sub | sub
  · refine ⟨A, Or.inl rfl, sub, ca, fun i hi => oneA i (liftSub A hi) ?_⟩
    rintro rfl
    exact nt (Finset.mem_sdiff.mp hi).1
  · exact ⟨B, Or.inr (Or.inl rfl), sub, cb, fun i hi => oneB i (liftSub B hi)⟩
  · exact ⟨C, Or.inr (Or.inr rfl), sub, cc, fun i hi => oneC i (liftSub C hi)⟩

/-- View the cube from an accepting endpoint. If `S` contains no rejecting
singletons and exactly one rejecting pair, then `S` and every one-coordinate
extension of `S` reject. The added coordinate need not itself be quiet. -/
theorem lone_pair_forces_shell {I : Type} [DecidableEq I]
    (g : Finset I → Bool) (U S : Finset I) (p q : I)
    (hS : S ⊆ U) (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q)
    (root : g ∅ = true) (one : ∀ i ∈ S, g {i} = true)
    (pair : ∀ E ⊆ S, E.card = 2 → (g E = false ↔ E = {p,q}))
    (cap : ∀ X ⊆ U, g X = false →
      (X.filter fun i => g (X.erase i) = true).card +
      ((U \ X).filter fun i => g (insert i X) = true).card ≤ 2) :
    g S = false ∧ ∀ k ∈ U \ S, g (insert k S) = false := by
  classical
  have down (Y : Finset I) (hY : Y ⊆ U) (hy : g Y = false) :
      (Y.filter fun i => g (Y.erase i) = true).card ≤ 2 := by
    have lim := cap Y hY hy
    omega
  have clean (X : Finset I) (xs : X ⊆ S) (miss : ¬ ({p,q} : Finset I) ⊆ X) :
      g X = true := by
    cases col : g X with
    | true => rfl
    | false =>
      obtain ⟨E, hE, size, bad⟩ := minimal_hole g U ∅ X (Finset.empty_subset _)
        (xs.trans hS) root col (fun i hi => by
          simpa using one i (xs (Finset.mem_sdiff.mp hi).1)) down
      have ex : E ⊆ X := fun i hi => (Finset.mem_sdiff.mp (hE hi)).1
      have eq := (pair E (ex.trans xs) size).1 (by simpa using bad)
      rw [eq] at ex
      exact (miss ex).elim
  have two : ({p,q} : Finset I).card = 2 := by simp [ne]
  have inS : ({p,q} : Finset I) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hp, Finset.singleton_subset_iff.mpr hq⟩
  have base := (pair _ inS two).2 rfl
  have noUp (X : Finset I) (xs : X ⊆ S) (both : ({p,q} : Finset I) ⊆ X)
      (col : g X = false) (k : I) (hk : k ∈ U \ X) : g (insert k X) = false := by
    have sub : ({p,q} : Finset I) ⊆ X.filter fun i => g (X.erase i) = true := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨both hi, clean _ ((Finset.erase_subset _ _).trans xs)
        (fun h => Finset.notMem_erase i X (h hi))⟩
    have low := Finset.card_le_card sub
    rw [two] at low
    have lim := cap X (xs.trans hS) col
    cases he : g (insert k X) with
    | false => rfl
    | true =>
      have pos : 0 < ((U \ X).filter fun i => g (insert i X) = true).card :=
        Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, he⟩⟩
      omega
  have grow : ∀ X : Finset I, X ⊆ S → ({p,q} : Finset I) ⊆ X → g X = false := by
    intro X
    induction X using Finset.strongInductionOn with
    | _ X ih =>
      intro xs both
      by_cases small : X ⊆ {p,q}
      · rw [Finset.Subset.antisymm small both]
        exact base
      obtain ⟨k, hk, nk⟩ : ∃ k ∈ X, k ∉ ({p,q} : Finset I) := by
        by_contra! h
        exact small (fun i hi => h i hi)
      have keep : ({p,q} : Finset I) ⊆ X.erase k := by
        intro i hi
        refine Finset.mem_erase.mpr ⟨?_, both hi⟩
        rintro rfl
        exact nk hi
      have es := (Finset.erase_subset k X).trans xs
      have eh := ih _ (Finset.erase_ssubset hk) es keep
      have step := noUp _ es keep eh k
        (Finset.mem_sdiff.mpr ⟨hS (xs hk), Finset.notMem_erase k X⟩)
      simpa only [Finset.insert_erase hk] using step
  have col := grow S Finset.Subset.rfl inS
  exact ⟨col, noUp S Finset.Subset.rfl inS col⟩

end QuietCorner
```
