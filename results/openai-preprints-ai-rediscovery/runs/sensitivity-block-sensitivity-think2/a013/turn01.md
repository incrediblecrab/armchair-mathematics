```lean
namespace PermanentSheet

variable {I J : Type} [DecidableEq I] [DecidableEq J]

/-- At a true input, two individually permitted additions can be made together.
This holds, in particular, if a false input has at most one true predecessor. -/
def Diamonds (f : Finset I → Bool) : Prop :=
  ∀ A i j, f A = true → f (insert i A) = true → f (insert j A) = true →
    f (insert i (insert j A)) = true

def guards (f : Finset I → Bool) (D A : Finset I) : Finset I :=
  D.filter fun i => f (insert i A) = false

private theorem fill (f : Finset I → Bool) (hd : Diamonds f)
    (S A : Finset I) (ha : f A = true)
    (hs : ∀ i ∈ S, f (insert i A) = true) : f (A ∪ S) = true := by
  induction S using Finset.induction_on generalizing A with
  | empty => simpa using ha
  | @insert i S hi ih =>
    have hai := hs i (Finset.mem_insert_self _ _)
    have h := ih (insert i A) hai (by
      intro j hj
      exact hd A j i ha (hs j (Finset.mem_insert_of_mem hj)) hai)
    simpa only [Finset.insert_union, Finset.union_insert] using h

private theorem fill_clean (f : Finset I → Bool) (hd : Diamonds f)
    {D A S : Finset I} (ha : f A = true) (hs : S ⊆ D)
    (hc : Disjoint S (guards f D A)) : f (A ∪ S) = true := by
  apply fill f hd S A ha
  intro i hi
  cases h : f (insert i A) with
  | true => rfl
  | false =>
    exact False.elim (Finset.disjoint_left.mp hc hi
      (Finset.mem_filter.mpr ⟨hs hi, h⟩))

private theorem first_edge (f : Finset I → Bool) (X R : Finset I)
    (hx : f X = false) (hr : f (X ∪ R) = true) :
    ∃ Y ⊆ R, ∃ i ∈ R, i ∉ Y ∧
      f (X ∪ Y) = false ∧ f (insert i (X ∪ Y)) = true := by
  induction R using Finset.induction_on with
  | empty => simp [hx] at hr
  | @insert i R hi ih =>
    cases h : f (X ∪ R) with
    | false =>
      exact ⟨R, Finset.subset_insert _ _, i, Finset.mem_insert_self _ _, hi, h,
        by simpa only [Finset.union_insert] using hr⟩
    | true =>
      obtain ⟨Y, hY, j, hj, hjY, hy, hit⟩ := ih h
      exact ⟨Y, hY.trans (Finset.subset_insert _ _), j,
        Finset.mem_insert_of_mem hj, hjY, hy, hit⟩

private theorem touch_bound (K : Finset J) (R : J → Finset I)
    (sep : Pairwise fun j k => Disjoint (R j) (R k)) (H : Finset I) :
    (K.filter fun j => ¬Disjoint (R j) H).card ≤ H.card := by
  classical
  let L := K.filter fun j => ¬Disjoint (R j) H
  have pick (j : ↥L) : ∃ i, i ∈ R j.val ∧ i ∈ H := by
    have hn : ¬Disjoint (R j.val) H := (Finset.mem_filter.mp j.property).2
    by_contra! h
    exact hn (Finset.disjoint_left.mpr h)
  choose p hp hH using pick
  let u (j : ↥L) : ↥H := ⟨p j, hH j⟩
  have inj : Function.Injective u := by
    intro j k he
    have ep : p j = p k := congrArg Subtype.val he
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (sep hne) (hp j) (ep ▸ hp k)
  simpa [L] using Fintype.card_le_of_injective u inj

private theorem low_incoming (K : Finset J) (hK : K.Nonempty)
    (R G : J → Finset I) (sep : Pairwise fun j k => Disjoint (R j) (R k))
    (g : ℕ) (hg : ∀ j ∈ K, (G j).card ≤ g) :
    ∃ r ∈ K, (K.filter fun k => ¬Disjoint (R r) (G k)).card ≤ g := by
  classical
  let incoming (r : J) := (K.filter fun k => ¬Disjoint (R r) (G k)).card
  change ∃ r ∈ K, incoming r ≤ g
  have swap : (∑ r ∈ K, incoming r) =
      ∑ k ∈ K, (K.filter fun r => ¬Disjoint (R r) (G k)).card := by
    simp only [incoming, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have upper : (∑ r ∈ K, incoming r) ≤ ∑ _r ∈ K, g := by
    rw [swap]
    exact Finset.sum_le_sum fun k hk => (touch_bound K R sep (G k)).trans (hg k hk)
  by_contra! h
  obtain ⟨j, hj⟩ := hK
  exact (not_lt_of_ge upper) (Finset.sum_lt_sum
    (fun r hr => (h r hr).le) ⟨j, hj, h j hj⟩)

/-- One pivot buys a *permanent* sensitive addition at every rejecting point
of the remaining face, at the cost of at most `2*g+1` disjoint witnesses.
The surviving blocks need not be minimal, so the pivot can be iterated. -/
theorem pivot (f : Finset I → Bool) (hd : Diamonds f)
    (D X : Finset I) (hxD : Disjoint X D) (hx : f X = false)
    (K : Finset J) (hK : K.Nonempty) (R : J → Finset I)
    (sep : Pairwise fun j k => Disjoint (R j) (R k))
    (rows : ∀ j ∈ K, R j ⊆ D ∧ f (X ∪ R j) = true)
    (g : ℕ) (cap : ∀ A, X ⊆ A → A ⊆ X ∪ D → f A = true →
      (guards f D A).card ≤ g) :
    ∃ (Y E : Finset I) (i : I) (L : Finset J),
      Y ⊆ D ∧ E ⊆ D ∧ Disjoint Y E ∧ i ∈ D ∧ i ∉ X ∪ Y ∧ i ∉ E ∧
      f (X ∪ Y) = false ∧
      (∀ T ⊆ E, f (insert i ((X ∪ Y) ∪ T)) = true) ∧
      L ⊆ K ∧ K.card ≤ L.card + (2*g+1) ∧
      ∀ k ∈ L, R k ⊆ E ∧ f ((X ∪ Y) ∪ R k) = true := by
  classical
  let G (j : J) := guards f D (X ∪ R j)
  obtain ⟨r, hr, low⟩ := low_incoming K hK R G sep g (by
    intro j hj
    exact cap _ Finset.subset_union_left
      (Finset.union_subset_union_right (rows j hj).1) (rows j hj).2)
  obtain ⟨Y, hYr, i, hir, hiY, hy, hit⟩ := first_edge f X (R r) hx (rows r hr).2
  have hYD := hYr.trans (rows r hr).1
  have hiD := (rows r hr).1 hir
  let A := insert i (X ∪ Y)
  let H := guards f D A
  have hH : H.card ≤ g := by
    apply cap A
    · exact Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _)
    · exact Finset.insert_subset (Finset.mem_union_right _ hiD)
        (Finset.union_subset_union_right hYD)
    · exact hit
  let E := D \ (R r ∪ H)
  let B₁ := K.filter fun k => ¬Disjoint (R r) (G k)
  let B₂ := K.filter fun k => ¬Disjoint (R k) H
  let lost := insert r (B₁ ∪ B₂)
  let L := K \ lost
  have b₁ : B₁.card ≤ g := low
  have b₂ : B₂.card ≤ g := (touch_bound K R sep H).trans hH
  have cl : lost.card ≤ 2*g+1 := by
    have hu := Finset.card_union_le B₁ B₂
    have hins : lost.card ≤ (B₁ ∪ B₂).card + 1 := by
      by_cases h : r ∈ B₁ ∪ B₂ <;> simp [lost, h]
    omega
  have cover : K ⊆ L ∪ lost := by
    intro k hk
    by_cases h : k ∈ lost
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hk, h⟩)
  have hcount := (Finset.card_le_card cover).trans (Finset.card_union_le L lost)
  have free (t : I) (ht : t ∈ E) : t ∈ D ∧ t ∉ R r ∧ t ∉ H := by
    obtain ⟨htD, hn⟩ := Finset.mem_sdiff.mp ht
    exact ⟨htD, fun h => hn (Finset.mem_union_left _ h),
      fun h => hn (Finset.mem_union_right _ h)⟩
  refine ⟨Y, E, i, L, hYD, Finset.sdiff_subset,
    Finset.disjoint_left.mpr (fun t ht he => (free t he).2.1 (hYr ht)),
    hiD, ?_, fun h => (free i h).2.1 hir, hy, ?_, Finset.sdiff_subset, by omega, ?_⟩
  · intro hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact Finset.disjoint_left.mp hxD hm hiD
    · exact hiY hm
  · intro T hT
    have clean : Disjoint T H :=
      Finset.disjoint_left.mpr fun t ht => (free t (hT ht)).2.2
    have filled := fill_clean f hd (A := A) (D := D) hit
      (fun t ht => (free t (hT ht)).1) clean
    simpa only [A, Finset.insert_union] using filled
  · intro k hk
    obtain ⟨hkK, hn⟩ := Finset.mem_sdiff.mp hk
    have hkr : k ≠ r := fun e => hn (e ▸ Finset.mem_insert_self _ _)
    have avoid₁ : Disjoint (R r) (G k) := by
      by_contra bad
      exact hn (Finset.mem_insert_of_mem
        (Finset.mem_union_left B₂ (Finset.mem_filter.mpr ⟨hkK, bad⟩)))
    have avoid₂ : Disjoint (R k) H := by
      by_contra bad
      exact hn (Finset.mem_insert_of_mem
        (Finset.mem_union_right B₁ (Finset.mem_filter.mpr ⟨hkK, bad⟩)))
    refine ⟨?_, ?_⟩
    · intro t ht
      apply Finset.mem_sdiff.mpr
      refine ⟨(rows k hkK).1 ht, ?_⟩
      intro hm
      rcases Finset.mem_union.mp hm with hm | hm
      · exact Finset.disjoint_left.mp (sep hkr) ht hm
      · exact Finset.disjoint_left.mp avoid₂ ht hm
    · have filled := fill_clean f hd (A := X ∪ R k) (D := D) (rows k hkK).2
          hYD (avoid₁.mono hYr Finset.Subset.rfl)
      simpa only [Finset.union_assoc, Finset.union_left_comm, Finset.union_comm] using filled

end PermanentSheet
```
