```lean
namespace PuncturedRows

private theorem delete_at {I : Type} (x : I → Bool) (B A : Finset I)
    {i : I} (hi : i ∈ A) (ho : i ∉ B) :
    flip (flip x (B ∪ A)) {i} = flip x (B ∪ A.erase i) := by
  classical
  funext k
  by_cases e : k = i
  · subst k
    simp [flip, hi, ho]
  · simp [flip, e]

private theorem extend_test {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) {u : ℕ}
    (cap : ∀ y, f y = false → sensitivityAt f y ≤ u)
    {B D : Finset I}
    (test : ∀ A ⊆ D \ B, A.card ≤ u → f (flip x (B ∪ A)) = true)
    (A : Finset I) (ha : A ⊆ D \ B) :
    f (flip x (B ∪ A)) = true := by
  classical
  cases he : f (flip x (B ∪ A)) with
  | true => rfl
  | false =>
    exfalso
    let bad := A.powerset.filter fun V => f (flip x (B ∪ V)) = false
    have hm : A ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, he⟩
    obtain ⟨V, hV, hmin⟩ :=
      Finset.exists_min_image bad (fun T : Finset I => T.card) ⟨A, hm⟩
    have hvA : V ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
    have hvf : f (flip x (B ∪ V)) = false := (Finset.mem_filter.mp hV).2
    have hc : V.card ≤ sensitivityAt f (flip x (B ∪ V)) := by
      unfold sensitivityAt
      apply Finset.card_le_card
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [delete_at x B V hi (Finset.mem_sdiff.mp (ha (hvA hi))).2, hvf]
      intro h
      have hm' : V.erase i ∈ bad := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset i V).trans hvA), h⟩
      exact (not_lt_of_ge (hmin _ hm')) (Finset.card_erase_lt_of_mem hi)
    have ht := test V (hvA.trans ha) (hc.trans (cap _ hvf))
    simp [hvf] at ht

/-- At most `u` disjoint rows can pass the radius-`u` endpoint test on a pool
of coordinates containing all but at most one coordinate of each row. -/
theorem punctured_test {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) {u : ℕ} (hx : f x = false)
    (cap : ∀ y, f y = false → sensitivityAt f y ≤ u)
    (R : Finset (Finset I)) (D : Finset I)
    (dis : ∀ B ∈ R, ∀ C ∈ R, B ≠ C → Disjoint B C)
    (thin : ∀ B ∈ R, (B \ D).card ≤ 1)
    (test : ∀ B ∈ R, ∀ A ⊆ D \ B, A.card ≤ u → f (flip x (B ∪ A)) = true) :
    R.card ≤ u := by
  classical
  let F (T : Finset I) := f (flip x T)
  have extend (B : Finset I) (hb : B ∈ R) (Q : Finset I)
      (hBQ : B ⊆ Q) (hQD : Q ⊆ B ∪ D) : F Q = true := by
    have hdif : Q \ B ⊆ D \ B := by
      intro k hk
      obtain ⟨hq, hn⟩ := Finset.mem_sdiff.mp hk
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp (hQD hq)).resolve_left hn, hn⟩
    have hh := extend_test f x cap (test B hb) (Q \ B) hdif
    have e : B ∪ (Q \ B) = Q := by
      ext k
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · exact fun h => h.elim (fun hk => hBQ hk) (fun hk => hk.1)
      · intro hk
        by_cases h : k ∈ B
        · exact Or.inl h
        · exact Or.inr ⟨hk, h⟩
    simpa only [e, F] using hh
  let bad := D.powerset.filter fun Q => F Q = false
  have hemp : F ∅ = false := by simpa [F, flip] using hx
  have ne : bad.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), hemp⟩⟩
  obtain ⟨S, hS, hmax⟩ :=
    Finset.exists_max_image bad (fun T : Finset I => T.card) ne
  have hSD : S ⊆ D := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hsf : F S = false := (Finset.mem_filter.mp hS).2
  have free (i : I) (hd : i ∈ D) (ho : i ∉ S) : F (insert i S) ≠ F S := by
    intro he
    have hm : insert i S ∈ bad := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hd hSD), he.trans hsf⟩
    have hh := hmax _ hm
    simp [Finset.card_insert_of_notMem ho] at hh
  have row (B : Finset I) (hb : B ∈ R) :
      ∃ i ∈ B, i ∉ S ∧ F (insert i S) ≠ F S := by
    by_cases h : ∃ i ∈ B, i ∈ D ∧ i ∉ S
    · obtain ⟨i, hi, hd, ho⟩ := h
      exact ⟨i, hi, ho, free i hd ho⟩
    have inside (k : I) (hk : k ∈ B) (hd : k ∈ D) : k ∈ S := by
      by_contra ho
      exact h ⟨k, hk, hd, ho⟩
    have missing : ∃ i ∈ B, i ∉ S := by
      by_contra! hn
      have hh := extend B hb S (fun k hk => hn k hk)
        (fun _ hk => Finset.mem_union_right B (hSD hk))
      simp [hsf] at hh
    obtain ⟨i, hi, ho⟩ := missing
    have hi' : i ∈ B \ D :=
      Finset.mem_sdiff.mpr ⟨hi, fun hd => ho (inside i hi hd)⟩
    have sub : B ⊆ insert i S := by
      intro k hk
      by_cases hd : k ∈ D
      · exact Finset.mem_insert_of_mem (inside k hk hd)
      · exact Finset.mem_insert.mpr (Or.inl
          ((Finset.card_le_one.mp (thin B hb)) k (Finset.mem_sdiff.mpr ⟨hk, hd⟩) i hi'))
    have hh := extend B hb (insert i S) sub
      (Finset.insert_subset (Finset.mem_union_left D hi)
        (fun _ hk => Finset.mem_union_right B (hSD hk)))
    exact ⟨i, hi, ho, by rw [hh, hsf]; decide⟩
  choose dir hmem hout hdiff using fun b : ↥R => row b.val b.property
  let U := Finset.univ.filter fun i =>
    f (flip (flip x S) {i}) ≠ f (flip x S)
  have inU (b : ↥R) : dir b ∈ U := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have e : flip (flip x S) {dir b} = flip x (insert (dir b) S) := by
      funext k
      by_cases hk : k = dir b
      · subst k
        simp [flip, hout b]
      · simp [flip, hk]
    rw [e]
    exact hdiff b
  let g (b : ↥R) : ↥U := ⟨dir b, inU b⟩
  have inj : Function.Injective g := by
    intro b c he
    have eqdir : dir b = dir c := congrArg Subtype.val he
    by_contra hn
    have hne : b.val ≠ c.val := fun h => hn (Subtype.ext h)
    exact (Finset.disjoint_left.mp (dis b.val b.property c.val c.property hne))
      (hmem b) (by rw [eqdir]; exact hmem c)
  have hc : R.card ≤ sensitivityAt f (flip x S) := by
    simpa [U, sensitivityAt] using Fintype.card_le_of_injective g inj
  exact hc.trans (cap _ hsf)

/-- For the `(2,6)` search, a punctured pool with no singleton spoilers
forces an entire false star: its two sensitive directions are exactly the
two coordinates of a spoiler at one row endpoint. -/
theorem forced_pair_star {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (hx : f x = false)
    (cap : ∀ y, f y = false → sensitivityAt f y ≤ 2)
    (R : Finset (Finset I)) (D : Finset I) (many : 2 < R.card)
    (dis : ∀ B ∈ R, ∀ C ∈ R, B ≠ C → Disjoint B C)
    (thin : ∀ B ∈ R, (B \ D).card ≤ 1)
    (clean : ∀ B ∈ R, ∀ A ⊆ D \ B, A.card ≤ 1 → f (flip x (B ∪ A)) = true) :
    ∃ B ∈ R, ∃ A ⊆ D \ B, A.card = 2 ∧ f (flip x (B ∪ A)) = false ∧
      (Finset.univ.filter fun i =>
        f (flip (flip x (B ∪ A)) {i}) ≠ f (flip x (B ∪ A))) = A := by
  classical
  have pair : ∃ B ∈ R, ∃ A ⊆ D \ B,
      A.card = 2 ∧ f (flip x (B ∪ A)) = false := by
    by_contra hn
    apply (Nat.not_le_of_lt many)
    apply punctured_test f x hx cap R D dis thin
    intro B hb A ha hc
    by_cases h : A.card ≤ 1
    · exact clean B hb A ha h
    · cases he : f (flip x (B ∪ A)) with
      | true => rfl
      | false => exact (hn ⟨B, hb, A, ha, by omega, he⟩).elim
  obtain ⟨B, hb, A, ha, hc, he⟩ := pair
  refine ⟨B, hb, A, ha, hc, he, Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hlt := Finset.card_erase_lt_of_mem hi
    have ht := clean B hb (A.erase i) ((Finset.erase_subset i A).trans ha) (by omega)
    rw [delete_at x B A hi (Finset.mem_sdiff.mp (ha hi)).2, ht, he]
    decide
  · rw [hc]
    exact cap _ he

end PuncturedRows
```
