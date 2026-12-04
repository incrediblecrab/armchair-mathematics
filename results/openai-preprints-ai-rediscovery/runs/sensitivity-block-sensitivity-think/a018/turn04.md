```lean
namespace OverlappingGuardRows

variable {I : Type} [DecidableEq I]

private theorem fill_face (ok : Finset I → Prop)
    (square : ∀ X i j, ok X → ok (insert i X) → ok (insert j X) →
      ok (insert i (insert j X)))
    (B V : Finset I) (hb : ok B) (adds : ∀ i ∈ V, ok (insert i B)) :
    ok (B ∪ V) := by
  have grow : ∀ T : Finset I, (∀ i ∈ T, ok (insert i B)) →
      ok (B ∪ T) ∧ ∀ i, ok (insert i B) → ok (insert i (B ∪ T)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [hb]
    | @insert j T hj ih =>
      intro h
      obtain ⟨hT, keep⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      have hj' := keep j (h j (Finset.mem_insert_self _ _))
      have e : B ∪ insert j T = insert j (B ∪ T) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_insert]
        tauto
      rw [e]
      exact ⟨hj', fun i hi => square _ i j hT (keep i hi) hj'⟩
  exact (grow V adds).1

/-- After erasing at most one coordinate, all surviving rows can reach a common
extension. That extension includes every surviving one-step addition of each
surviving row. -/
def Coherent (D : Finset I) (rows : Finset (Finset I))
    (ok : Finset I → Prop) (reach : Finset I → Finset I → Prop) : Prop :=
  ∀ E ⊆ D, E.card ≤ 1 → ∃ M ⊆ D, Disjoint M E ∧
    ∀ B ∈ rows, Disjoint B E →
      reach B M ∧ B ⊆ M ∧ ∀ i ∈ D, i ∉ E → ok (insert i B) → i ∈ M

/-- One disjoint witness suffices: if it can add a coordinate of `C`, then
every row can add that coordinate, even a row overlapping `C`. -/
theorem coordinate_unanimity (D : Finset I) (rows : Finset (Finset I))
    (ok : Finset I → Prop) (reach : Finset I → Finset I → Prop)
    (inside : ∀ B ∈ rows, B ⊆ D)
    (valid : ∀ B ∈ rows, ∀ Y, reach B Y → ok Y)
    (meet : ∀ B ∈ rows, ∀ Y Z, reach B Y → reach B Z → reach B (Y ∩ Z))
    (coh : Coherent D rows ok reach)
    {B C T : Finset I} (hb : B ∈ rows) (hc : C ∈ rows) (ht : T ∈ rows)
    (htc : Disjoint T C) {i : I} (hi : i ∈ C) (htadd : ok (insert i T)) :
    ok (insert i B) := by
  classical
  let Q (n : ℕ) := ∃ Y : Finset I,
    Y ⊆ D ∧ reach B Y ∧ insert i B ⊆ Y ∧ Y.card = n
  obtain ⟨M₀, hm₀, _, start⟩ := coh ∅ (Finset.empty_subset _) (by simp)
  have sb := start B hb (by simp)
  have sc := start C hc (by simp)
  have existsQ : ∃ n, Q n :=
    ⟨M₀.card, M₀, hm₀, sb.1, Finset.insert_subset (sc.2.1 hi) sb.2.1, rfl⟩
  obtain ⟨Y, hYD, hy, hBY, hcard⟩ := Nat.find_spec existsQ
  have small : Y ⊆ insert i B := by
    intro k hk
    by_contra hn
    have hkb : k ∉ B := fun h => hn (Finset.mem_insert_of_mem h)
    have hki : k ≠ i := fun e => hn (e ▸ Finset.mem_insert_self _ _)
    obtain ⟨M, _, hm, common⟩ :=
      coh {k} (Finset.singleton_subset_iff.mpr (hYD hk)) (by simp)
    have fromB := common B hb (Finset.disjoint_singleton_right.mpr hkb)
    have him : i ∈ M := by
      by_cases hkc : k ∈ C
      · have hkt : k ∉ T := fun h => Finset.disjoint_left.mp htc h hkc
        have fromT := common T ht (Finset.disjoint_singleton_right.mpr hkt)
        exact fromT.2.2 i (inside C hc hi) (by simpa using hki.symm) htadd
      · exact (common C hc (Finset.disjoint_singleton_right.mpr hkc)).2.1 hi
    have subM : insert i B ⊆ M := Finset.insert_subset him fromB.2.1
    have q : Q (Y ∩ M).card :=
      ⟨Y ∩ M, fun _ h => hYD (Finset.mem_inter.mp h).1,
        meet B hb Y M hy fromB.1,
        fun _ h => Finset.mem_inter.mpr ⟨hBY h, subM h⟩, rfl⟩
    have lower := Nat.find_min' existsQ q
    have eqY : Y ∩ M = Y := Finset.eq_of_subset_of_card_le
      Finset.inter_subset_left (by omega)
    have hk' : k ∈ Y ∩ M := eqY.symm ▸ hk
    exact Finset.disjoint_left.mp hm (Finset.mem_inter.mp hk').2
      (Finset.mem_singleton_self k)
  exact (Finset.Subset.antisymm small hBY) ▸ valid B hb Y hy

/-- For overlapping rows, a universal guard need only be supplied by disjoint
rows. All rows without such a guard are hit simultaneously by sensitive
additions at one rejecting input. -/
theorem common_rejecting_star (D : Finset I) (rows : Finset (Finset I))
    (ok : Finset I → Prop) (reach : Finset I → Finset I → Prop)
    (zero : ¬ ok ∅) (accept : ∀ B ∈ rows, ok B) (inside : ∀ B ∈ rows, B ⊆ D)
    (square : ∀ X i j, ok X → ok (insert i X) → ok (insert j X) →
      ok (insert i (insert j X)))
    (valid : ∀ B ∈ rows, ∀ Y, reach B Y → ok Y)
    (meet : ∀ B ∈ rows, ∀ Y Z, reach B Y → reach B Z → reach B (Y ∩ Z))
    (coh : Coherent D rows ok reach) :
    ∃ X ⊆ D, ¬ ok X ∧ ∀ B ∈ rows,
      (∃ i ∈ B, ∀ T ∈ rows, Disjoint T B → ¬ ok (insert i T)) ∨
      (∃ i ∈ B, i ∉ X ∧ ok (insert i X)) := by
  classical
  let freeRow (C : Finset I) :=
    ∀ i ∈ C, ∃ T ∈ rows, Disjoint T C ∧ ok (insert i T)
  let H := rows.filter freeRow
  let U : Finset I := H.biUnion id
  have decode {i : I} (hi : i ∈ U) :
      ∃ C ∈ rows, freeRow C ∧ i ∈ C := by
    obtain ⟨C, hc, hiC⟩ := Finset.mem_biUnion.mp hi
    exact ⟨C, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2, hiC⟩
  have subD : U ⊆ D := by
    intro i hi
    obtain ⟨C, hc, _, hiC⟩ := decode hi
    exact inside C hc hiC
  have add (B : Finset I) (hb : B ∈ rows) (i : I) (hi : i ∈ U) :
      ok (insert i B) := by
    obtain ⟨C, hc, free, hiC⟩ := decode hi
    obtain ⟨T, ht, dis, hT⟩ := free i hiC
    exact coordinate_unanimity D rows ok reach inside valid meet coh hb hc ht dis hiC hT
  let Q (n : ℕ) := ∃ X : Finset I, X ⊆ U ∧ ¬ ok X ∧ U.card - X.card = n
  have ex : ∃ n, Q n :=
    ⟨_, ∅, Finset.empty_subset _, zero, rfl⟩
  obtain ⟨X, hX, fail, price⟩ := Nat.find_spec ex
  have border (i : I) (hi : i ∈ U) (hne : i ∉ X) : ok (insert i X) := by
    by_contra bad
    have sub := Finset.insert_subset hi hX
    have q : Q (U.card - (insert i X).card) := ⟨_, sub, bad, rfl⟩
    have low := Nat.find_min' ex q
    have lim := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem hne] at low lim
    omega
  refine ⟨X, fun _ h => subD (hX h), fail, ?_⟩
  intro B hb
  by_cases hf : freeRow B
  · right
    have hBU : B ⊆ U := fun _ hi =>
      Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hb, hf⟩, hi⟩
    have miss : ¬ B ⊆ X := by
      intro hBX
      have filled := fill_face ok square B X (accept B hb) (fun i hi => add B hb i (hX hi))
      exact fail (Finset.union_eq_right.mpr hBX ▸ filled)
    obtain ⟨i, hi, hne⟩ := Finset.not_subset.mp miss
    exact ⟨i, hi, hne, border i (hBU hi) hne⟩
  · left
    by_contra! h
    apply hf
    intro i hi
    exact h i hi

end OverlappingGuardRows
```
