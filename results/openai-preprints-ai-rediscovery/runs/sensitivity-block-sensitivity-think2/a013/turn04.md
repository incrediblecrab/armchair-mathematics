```lean
namespace RowSeparator

variable {I J : Type} [DecidableEq I] [DecidableEq J]

def Squares (f : Finset I → Bool) : Prop :=
  ∀ A i j, f A = true → f (insert i A) = true → f (insert j A) = true →
    f (insert i (insert j A)) = true

def OneRepair (f : Finset I → Bool) : Prop :=
  ∀ A z i j, f A = true → f (insert z A) = false →
    f (insert i (insert z A)) = true → f (insert j (insert z A)) = true → i = j

inductive Walk (f : Finset I → Bool) (A : Finset I) : Finset I → Prop where
  | start (h : f A = true) : Walk f A A
  | add {X : Finset I} (p : Walk f A X) (i : I) (h : f (insert i X) = true) :
      Walk f A (insert i X)

variable {f : Finset I → Bool}

private theorem Walk.hit {A X : Finset I} (p : Walk f A X) : f X = true := by
  cases p with
  | start h => exact h
  | add _ _ h => exact h

private theorem Walk.sub {A X : Finset I} (p : Walk f A X) : A ⊆ X := by
  induction p with
  | start _ => exact Finset.Subset.rfl
  | add _ _ _ ih => exact ih.trans (Finset.subset_insert _ _)

private theorem cat {A B C : Finset I} (p : Walk f A B) (q : Walk f B C) :
    Walk f A C := by
  induction q with
  | start _ => exact p
  | add _ i h ih => exact .add ih i h

private theorem liftBit (sq : Squares f) {A X : Finset I}
    (p : Walk f A X) (i : I) (hi : f (insert i A) = true) :
    Walk f (insert i A) (insert i X) := by
  induction p with
  | start _ => exact .start hi
  | @add X p j hj ih =>
    rw [Finset.insert_comm i j]
    exact .add ih j (sq X j i p.hit hj ih.hit)

private theorem union_of_sub {X Y : Finset I} (h : X ⊆ Y) : X ∪ Y = Y := by
  ext i
  simp only [Finset.mem_union]
  exact ⟨fun e => e.elim (fun hi => h hi) id, Or.inr⟩

private theorem walk_union (sq : Squares f) {A X Y : Finset I}
    (p : Walk f A X) (q : Walk f A Y) : Walk f X (X ∪ Y) := by
  induction p with
  | start _ => simpa only [union_of_sub q.sub] using q
  | @add X p i hi ih =>
    rw [Finset.insert_union]
    exact liftBit sq ih i hi

private theorem between (sq : Squares f) {A X Y : Finset I}
    (p : Walk f A X) (q : Walk f A Y) (h : X ⊆ Y) : Walk f X Y := by
  simpa only [union_of_sub h] using walk_union sq p q

private theorem mandatory (sq : Squares f) (one : OneRepair f)
    {A Y : Finset I} (p : Walk f A Y) {z i : I}
    (avoid : i ∉ Y) (off : f (insert z A) = false)
    (hi : f (insert i A) = true) (fixes : f (insert z (insert i A)) = true) :
    f (insert z Y) = false := by
  induction p with
  | start _ => exact off
  | @add X p j hj ih =>
    have ni : i ∉ X := fun h => avoid (Finset.mem_insert_of_mem h)
    have ne : i ≠ j := by
      rintro rfl
      exact avoid (Finset.mem_insert_self _ _)
    have still := ih ni
    have fixesX := (liftBit sq (liftBit sq p i hi) z fixes).hit
    cases e : f (insert z (insert j X)) with
    | false => rfl
    | true =>
      exact (ne (one X z i j p.hit still
        (by rw [Finset.insert_comm i z]; exact fixesX)
        (by rw [Finset.insert_comm j z]; exact e))).elim

private theorem disjoint_unlock (sq : Squares f) (one : OneRepair f)
    {A X Y : Finset I} {z : I} (p : Walk f A X) (q : Walk f A Y)
    (meet : ∀ i ∈ X, i ∈ Y → i ∈ A)
    (hitX : f (insert z X) = true) (hitY : f (insert z Y) = true) :
    f (insert z A) = true := by
  induction p with
  | start _ => exact hitX
  | @add X p i hi ih =>
    by_cases earlier : f (insert z X) = true
    · exact ih (fun t ht htY => meet t (Finset.mem_insert_of_mem ht) htY) earlier
    · have off : f (insert z X) = false := by
        cases e : f (insert z X) with
        | false => rfl
        | true => exact (earlier e).elim
      have niX : i ∉ X := fun h =>
        earlier (by simpa only [Finset.insert_eq_of_mem h] using hitX)
      have niY : i ∉ Y := fun h =>
        niX (p.sub (meet i (Finset.mem_insert_self _ _) h))
      have avoid : i ∉ X ∪ Y := fun h => (Finset.mem_union.mp h).elim niX niY
      have bad := mandatory sq one (walk_union sq p q) avoid off hi hitX
      have good := (liftBit sq (walk_union sq q p) z hitY).hit
      rw [Finset.union_comm Y X] at good
      simp [bad] at good

private theorem walk_inter (sq : Squares f) (one : OneRepair f)
    {A X Y : Finset I} (p : Walk f A X) (q : Walk f A Y) :
    Walk f A (X ∩ Y) := by
  induction p with
  | start ha =>
    have e : A ∩ Y = A := by
      ext t
      simp only [Finset.mem_inter]
      exact ⟨And.left, fun h => ⟨h, q.sub h⟩⟩
    rw [e]
    exact .start ha
  | @add X p i hi ih =>
    by_cases hy : i ∈ Y
    · have e : (insert i X) ∩ Y = insert i (X ∩ Y) := by
        ext t
        by_cases ht : t = i
        · subst t; simp [hy]
        · simp [ht]
      rw [e]
      apply Walk.add ih
      exact disjoint_unlock sq one
        (between sq ih p (fun _ h => (Finset.mem_inter.mp h).1))
        (between sq ih q (fun _ h => (Finset.mem_inter.mp h).2))
        (fun _ hx hY => Finset.mem_inter.mpr ⟨hx, hY⟩)
        hi (by simpa only [Finset.insert_eq_of_mem hy] using q.hit)
    · have e : (insert i X) ∩ Y = X ∩ Y := by
        ext t
        by_cases ht : t = i
        · subst t; simp [hy]
        · simp [ht]
      rw [e]
      exact ih

private def Join (f : Finset I → Bool) (A B : Finset I) : Prop :=
  Walk f A (A ∪ B) ∧ Walk f B (A ∪ B)

private def Bridge (f : Finset I → Bool) (U A B : Finset I) : Prop :=
  ∃ T ⊆ U, Walk f A T ∧ Walk f B T

private theorem bridge_trans (sq : Squares f) {U A B C : Finset I}
    (p : Bridge f U A B) (q : Bridge f U B C) : Bridge f U A C := by
  obtain ⟨X, hx, ax, bx⟩ := p
  obtain ⟨Y, hy, by', cy⟩ := q
  refine ⟨X ∪ Y, Finset.union_subset hx hy, cat ax (walk_union sq bx by'), ?_⟩
  rw [Finset.union_comm]
  exact cat cy (walk_union sq by' bx)

def guardsIn (f : Finset I → Bool) (A B : Finset I) : Finset I :=
  B.filter fun i => f (insert i A) = false

private theorem walk_fill (sq : Squares f) (A S : Finset I) (ha : f A = true)
    (hs : ∀ i ∈ S, f (insert i A) = true) : Walk f A (A ∪ S) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Walk.start ha)
  | @insert i S hi ih =>
    have p := ih (fun j hj => hs j (Finset.mem_insert_of_mem hj))
    rw [Finset.union_insert]
    exact .add p i (liftBit sq p i (hs i (Finset.mem_insert_self _ _))).hit

private theorem good_bit {A B : Finset I} {i : I} (hi : i ∈ B)
    (hn : i ∉ guardsIn f A B) : f (insert i A) = true := by
  cases e : f (insert i A) with
  | true => rfl
  | false => exact (hn (Finset.mem_filter.mpr ⟨hi, e⟩)).elim

private theorem free_walk (sq : Squares f) {A B : Finset I} (ha : f A = true)
    (h : (guardsIn f A B).card = 0) : Walk f A (A ∪ B) := by
  have e := Finset.card_eq_zero.mp h
  exact walk_fill sq A B ha (fun _ hi => good_bit hi (by simp [e]))

private theorem almost_walk (sq : Squares f) {A B : Finset I} (ha : f A = true)
    (h : (guardsIn f A B).card ≤ 1) (hit : f (A ∪ B) = true) : Walk f A (A ∪ B) := by
  by_cases hz : (guardsIn f A B).Nonempty
  · obtain ⟨z, hz⟩ := hz
    have e : {z} = guardsIn f A B := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hz) (by simpa using h)
    have p := walk_fill sq A (B.erase z) ha (by
      intro i hi
      obtain ⟨hne, hiB⟩ := Finset.mem_erase.mp hi
      apply good_bit hiB
      rw [← e]
      simpa using hne)
    have eq : insert z (A ∪ B.erase z) = A ∪ B := by
      rw [← Finset.union_insert, Finset.insert_erase (Finset.mem_filter.mp hz).1]
    rw [← eq]
    exact .add p z (by rw [eq]; exact hit)
  · exact free_walk sq ha (by simp [Finset.not_nonempty_iff_eq_empty.mp hz])

private theorem cheap_join (sq : Squares f) {A B : Finset I}
    (ha : f A = true) (hb : f B = true)
    (h : (guardsIn f A B).card + (guardsIn f B A).card < 2) : Join f A B := by
  have h₁ : (guardsIn f A B).card ≤ 1 := by omega
  have h₂ : (guardsIn f B A).card ≤ 1 := by omega
  have hit : f (A ∪ B) = true := by
    by_cases z : (guardsIn f A B).card = 0
    · exact (free_walk sq ha z).hit
    · rw [Finset.union_comm]
      exact (free_walk sq hb (B := A) (by omega)).hit
  exact ⟨almost_walk sq ha h₁ hit, by
    rw [Finset.union_comm] at hit ⊢
    exact almost_walk sq hb h₂ hit⟩

private theorem cut_region (sq : Squares f) (one : OneRepair f)
    (K : Finset J) (R : J → Finset I)
    (sep : Pairwise fun j k => Disjoint (R j) (R k))
    {a b : J} (ha : a ∈ K) (hb : b ∈ K) (no : ¬Join f (R a) (R b)) :
    ∃ D ⊆ K, (K \ D).card ≤ 1 ∧ a ∈ D ∧ b ∈ D ∧
      ¬Bridge f (D.biUnion R) (R a) (R b) := by
  classical
  let U := K.biUnion R
  by_cases con : Bridge f U (R a) (R b)
  · let F := U.powerset.filter fun T => Walk f (R a) T ∧ Walk f (R b) T
    have mem (T : Finset I) : T ∈ F ↔ T ⊆ U ∧ Walk f (R a) T ∧ Walk f (R b) T := by
      simp only [F, Finset.mem_filter, Finset.mem_powerset]
    obtain ⟨T, ht, p, q⟩ := con
    obtain ⟨M, hm, least⟩ := Finset.exists_min_image F (fun S => S.card)
      ⟨T, (mem T).2 ⟨ht, p, q⟩⟩
    obtain ⟨hMU, pa, pb⟩ := (mem M).1 hm
    obtain ⟨i, hi, outside⟩ : ∃ i ∈ M, i ∉ R a ∪ R b := by
      by_contra! h
      have e := Finset.Subset.antisymm h (Finset.union_subset pa.sub pb.sub)
      apply no
      exact ⟨e ▸ pa, e ▸ pb⟩
    obtain ⟨l, hl, hil⟩ := Finset.mem_biUnion.mp (hMU hi)
    have al : a ≠ l := fun e => outside (Finset.mem_union_left _ (e.symm ▸ hil))
    have bl : b ≠ l := fun e => outside (Finset.mem_union_right _ (e.symm ▸ hil))
    refine ⟨K.erase l, Finset.erase_subset _ _, ?_, Finset.mem_erase.mpr ⟨al, ha⟩,
      Finset.mem_erase.mpr ⟨bl, hb⟩, ?_⟩
    · have sub : K \ K.erase l ⊆ {l} := by
        intro j hj
        obtain ⟨hjK, hn⟩ := Finset.mem_sdiff.mp hj
        exact Finset.mem_singleton.mpr (by
          by_contra ne
          exact hn (Finset.mem_erase.mpr ⟨ne, hjK⟩))
      simpa using Finset.card_le_card sub
    · rintro ⟨S, hS, sa, sb⟩
      have hN := least (M ∩ S) ((mem _).2 ⟨Finset.inter_subset_left.trans hMU,
        walk_inter sq one pa sa, walk_inter sq one pb sb⟩)
      have e : M ∩ S = M := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hN
      have hiS := (Finset.mem_inter.mp (show i ∈ M ∩ S by rw [e]; exact hi)).2
      obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp (hS hiS)
      exact Finset.disjoint_left.mp (sep (Finset.mem_erase.mp hj).1) hij hil
  · exact ⟨K, Finset.Subset.rfl, by simp, ha, hb, con⟩

/-- Either removing at most one row separates two nonempty parts with at
least two guard incidences per cross-pair, or the whole family is rigid:
each row has a bit guarded by *every* other row, except for rows that
simultaneously furnish distinct sensitive additions at one rejecting input. -/
theorem separator_or_rigid (sq : Squares f) (one : OneRepair f)
    (origin : f ∅ = false) (K : Finset J) (R : J → Finset I)
    (sep : Pairwise fun j k => Disjoint (R j) (R k))
    (rows : ∀ j ∈ K, f (R j) = true) :
    (∃ D ⊆ K, (K \ D).card ≤ 1 ∧ ∃ L ⊆ D, L.Nonempty ∧ (D \ L).Nonempty ∧
      ∀ j ∈ L, ∀ k ∈ D \ L,
        2 ≤ (guardsIn f (R j) (R k)).card + (guardsIn f (R k) (R j)).card) ∨
    (∃ H ⊆ K, ∃ M : Finset I, f M = false ∧
      (∀ k ∈ H, ∃ i ∈ R k, f (insert i M) = true) ∧
      ∀ k ∈ K, k ∉ H → ∃ z ∈ R k, ∀ l ∈ K, l ≠ k → f (insert z (R l)) = false) := by
  classical
  by_cases allJ : ∀ j ∈ K, ∀ k ∈ K, Join f (R j) (R k)
  · right
    let H := K.filter fun k => ∀ j ∈ K, ∀ z ∈ R k, f (insert z (R j)) = true
    let V := H.biUnion R
    let F := V.powerset.filter fun S => f S = false
    have mem (S : Finset I) : S ∈ F ↔ S ⊆ V ∧ f S = false := by
      simp only [F, Finset.mem_filter, Finset.mem_powerset]
    obtain ⟨M, hm, maximal⟩ := Finset.exists_max_image F (fun S => S.card)
      ⟨∅, (mem _).2 ⟨Finset.empty_subset _, origin⟩⟩
    obtain ⟨hmV, off⟩ := (mem M).1 hm
    refine ⟨H, Finset.filter_subset _ _, M, off, ?_, ?_⟩
    · intro k hk
      have hkK := (Finset.mem_filter.mp hk).1
      obtain ⟨i, hi, ni⟩ : ∃ i ∈ R k, i ∉ M := by
        by_contra! sub
        have good := walk_fill sq (R k) M (rows k hkK) (by
          intro z hz
          obtain ⟨l, hl, hzl⟩ := Finset.mem_biUnion.mp (hmV hz)
          exact (Finset.mem_filter.mp hl).2 k hkK z hzl)
        have h := good.hit
        rw [union_of_sub sub, off] at h
        contradiction
      refine ⟨i, hi, ?_⟩
      cases h : f (insert i M) with
      | true => rfl
      | false =>
        have bad := maximal (insert i M) ((mem _).2 ⟨Finset.insert_subset
          (Finset.mem_biUnion.mpr ⟨k, hk, hi⟩) hmV, h⟩)
        simp [ni] at bad
    · intro k hk hn
      obtain ⟨j, hj, z, hz, bad⟩ : ∃ j ∈ K, ∃ z ∈ R k, f (insert z (R j)) ≠ true := by
        by_contra! good
        exact hn (Finset.mem_filter.mpr ⟨hk, good⟩)
      refine ⟨z, hz, ?_⟩
      intro l hl hlk
      cases e : f (insert z (R l)) with
      | false => rfl
      | true =>
        obtain ⟨p, _⟩ := allJ j hj k hk
        obtain ⟨q, r⟩ := allJ j hj l hl
        apply False.elim
        apply bad
        apply disjoint_unlock sq one p q
        · intro i hx hy
          rcases Finset.mem_union.mp hx with h | h
          · exact h
          rcases Finset.mem_union.mp hy with h' | h'
          · exact h'
          exact (Finset.disjoint_left.mp (sep hlk) h' h).elim
        · rw [Finset.insert_eq_of_mem (Finset.mem_union_right _ hz)]
          exact p.hit
        · exact (liftBit sq r z e).hit
  · left
    push_neg at allJ
    obtain ⟨a, ha, b, hb, no⟩ := allJ
    obtain ⟨D, hDK, size, haD, hbD, cut⟩ := cut_region sq one K R sep ha hb no
    let U := D.biUnion R
    let L := D.filter fun j => Bridge f U (R a) (R j)
    have sub (j : J) (hj : j ∈ D) : R j ⊆ U :=
      fun _ hi => Finset.mem_biUnion.mpr ⟨j, hj, hi⟩
    have haL : a ∈ L := Finset.mem_filter.mpr ⟨haD, R a, sub a haD,
      .start (rows a ha), .start (rows a ha)⟩
    have hbL : b ∉ L := fun h => cut (Finset.mem_filter.mp h).2
    refine ⟨D, hDK, size, L, Finset.filter_subset _ _, ⟨a, haL⟩,
      ⟨b, Finset.mem_sdiff.mpr ⟨hbD, hbL⟩⟩, ?_⟩
    intro j hj k hk
    obtain ⟨hjD, con⟩ := Finset.mem_filter.mp hj
    obtain ⟨hkD, notL⟩ := Finset.mem_sdiff.mp hk
    by_contra! cheap
    obtain ⟨p, q⟩ := cheap_join sq (rows j (hDK hjD)) (rows k (hDK hkD)) cheap
    exact notL (Finset.mem_filter.mpr ⟨hkD, bridge_trans sq con
      ⟨R j ∪ R k, Finset.union_subset (sub j hjD) (sub k hkD), p, q⟩⟩)

end RowSeparator
```
