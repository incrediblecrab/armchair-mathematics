```lean
namespace CommonReturn

private theorem hit_count {I : Type} (T : Finset (Finset I)) (G : Finset I)
    (sep : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B)
    (hit : ∀ A ∈ T, ∃ i ∈ G, i ∈ A) :
    T.card ≤ G.card := by
  classical
  let pick (A : ↥T) : I := Classical.choose (hit A.val A.property)
  have hp (A : ↥T) : pick A ∈ G ∧ pick A ∈ A.val :=
    Classical.choose_spec (hit A.val A.property)
  calc
    T.card = T.attach.card := by simp
    _ ≤ G.card := by
      refine Finset.card_le_card_of_injOn pick (fun A _ => (hp A).1) ?_
      intro A _ B _ he
      apply Subtype.ext
      by_contra hn
      have hb : pick A ∈ B.val := he.symm ▸ (hp B).2
      exact Finset.disjoint_left.mp (sep _ A.property _ B.property hn) (hp A).2 hb

private theorem quiet_family {K : Type} (R : K → K → Prop)
    (hr : ∀ i, ¬ R i i) (q n : ℕ) :
    ∀ S : Finset K, S.card ≤ n →
      (∀ a ∈ S, (S.filter (R a)).card ≤ q) →
      ∃ J ⊆ S, S.card ≤ (2*q+1)*J.card ∧
        ∀ i ∈ J, ∀ j ∈ J, ¬ R i j := by
  classical
  induction n with
  | zero =>
    intro S hn _
    exact ⟨∅, Finset.empty_subset _, by simpa using hn, by simp⟩
  | succ n ih =>
    intro S hn hd
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
    have expand (T : Finset K) (P : K → Prop) :
        (T.filter P).card = ∑ i ∈ T, (if P i then (1 : ℕ) else 0) := by
      calc
        (T.filter P).card = ∑ _i ∈ T.filter P, (1 : ℕ) := by simp
        _ = _ := by rw [Finset.sum_filter]
    have balance :
        (∑ a ∈ S, (S.filter fun j => R j a).card) =
          ∑ a ∈ S, (S.filter (R a)).card := by
      simp only [expand]
      rw [Finset.sum_comm]
    have low : ∃ a ∈ S, (S.filter fun j => R j a).card ≤ q := by
      by_contra! no
      obtain ⟨a, ha⟩ := hs
      have lt : (∑ _i ∈ S, q) < ∑ i ∈ S, (S.filter fun j => R j i).card :=
        Finset.sum_lt_sum (fun i hi => (no i hi).le) ⟨a, ha, no a ha⟩
      rw [balance] at lt
      exact (not_lt_of_ge (Finset.sum_le_sum hd)) lt
    obtain ⟨a, ha, hin⟩ := low
    let A := S.filter (R a)
    let B := S.filter fun j => R j a
    let D := insert a (A ∪ B)
    let U := S \ D
    have su : U ⊆ S := fun _ h => (Finset.mem_sdiff.mp h).1
    have na : a ∉ U := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
    have sub : insert a U ⊆ S := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ha
      · exact su hj
    have dec : U.card ≤ n := by
      have hh := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem na] at hh
      omega
    have du (j : K) (hj : j ∈ U) : (U.filter (R j)).card ≤ q := by
      refine le_trans (Finset.card_le_card (t := S.filter (R j)) ?_) (hd j (su hj))
      intro k hk
      exact Finset.mem_filter.mpr ⟨su (Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2⟩
    obtain ⟨J, hJU, size, clean⟩ := ih U dec du
    have naJ : a ∉ J := fun h => na (hJU h)
    have sep (j : K) (hj : j ∈ U) : ¬ R a j ∧ ¬ R j a := by
      obtain ⟨hjS, hjD⟩ := Finset.mem_sdiff.mp hj
      constructor <;> intro r <;> apply hjD <;> simp [D, A, B, hjS, r]
    have smallD : D.card ≤ 2*q+1 := by
      have hA : A.card ≤ q := hd a ha
      change B.card ≤ q at hin
      change (insert a (A ∪ B)).card ≤ 2*q+1
      have h₁ := Finset.card_insert_le a (A ∪ B)
      have h₂ := Finset.card_union_le A B
      omega
    have cov : S ⊆ U ∪ D := by
      intro j hj
      by_cases h : j ∈ D
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, h⟩)
    have bound := (Finset.card_le_card cov).trans (Finset.card_union_le U D)
    refine ⟨insert a J, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ha
      · exact su (hJU hj)
    · have h : S.card ≤ (2*q+1)*J.card + (2*q+1) := by omega
      simpa [naJ, Nat.mul_add] using h
    · intro i hi j hj
      rcases Finset.mem_insert.mp hi with hiA | hiJ
      · rw [hiA]
        rcases Finset.mem_insert.mp hj with hjA | hjJ
        · rw [hjA]
          exact hr a
        · exact (sep j (hJU hjJ)).1
      · rcases Finset.mem_insert.mp hj with hjA | hjJ
        · rw [hjA]
          exact (sep i (hJU hiJ)).2
        · exact clean i hiJ j hjJ

private theorem flip_add {I : Type} [DecidableEq I] (x : I → Bool)
    (A : Finset I) (i : I) (hi : i ∉ A) :
    flip x (insert i A) = flip (flip x A) {i} := by
  classical
  funext k
  by_cases hk : k = i
  · subst k
    simp [flip, hi]
  · simp [flip, hk]

theorem common_return_face {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (rows : Finset (Finset I)) (t : ℕ)
    (hd : ∀ A ∈ rows, ∀ B ∈ rows, A ≠ B → Disjoint A B)
    (hit : ∀ B ∈ rows, f (flip x B) ≠ f x)
    (large : (2 * sensitivity f + 1) * (sensitivity f + t) < rows.card) :
    ∃ (D : Finset I) (F : Finset (Finset I)), f (flip x D) = f x ∧
      F ⊆ rows ∧ t < F.card ∧
      ∀ B ∈ F, B ⊆ D ∧ ∀ i ∈ D, f (flip x (insert i B)) ≠ f x := by
  classical
  let R (A B : Finset I) : Prop :=
    ∃ k ∈ B, k ∉ A ∧ f (flip x (insert k A)) = f x
  have loopless (A : Finset I) : ¬ R A A := by
    rintro ⟨k, hk, hn, _⟩
    exact hn hk
  have peel (P : Finset I → Prop) {B : Finset I}
      (h : B ∈ @Finset.filter _ P (fun b => Classical.propDecidable (P b)) rows) :
      B ∈ rows ∧ P B := by
    simpa only [Finset.mem_filter] using h
  have out (A : Finset I) (hA : A ∈ rows) :
      (@Finset.filter _ (R A) (fun B => Classical.propDecidable (R A B)) rows).card
        ≤ sensitivity f := by
    calc
      _ ≤ sensitivityAt f (flip x A) := by
        unfold sensitivityAt
        apply hit_count
        · intro B hB C hC
          exact hd B (peel (R A) hB).1 C (peel (R A) hC).1
        · intro B hB
          obtain ⟨k, hk, hn, he⟩ := (peel (R A) hB).2
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hk⟩
          rw [← flip_add x A k hn, he]
          exact (hit A hA).symm
      _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
  obtain ⟨J, hJ, size, clean⟩ :=
    quiet_family R loopless (sensitivity f) rows.card rows le_rfl out
  have big : sensitivity f + t < J.card := by
    by_contra! h
    exact (not_lt_of_ge (size.trans (Nat.mul_le_mul_left _ h))) large
  let U : Finset I := J.biUnion id
  let choices := U.powerset.filter fun D => f (flip x D) = f x
  have emptyFlip : flip x (∅ : Finset I) = x := by
    funext i
    simp [flip]
  have ne : choices.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), congrArg f emptyFlip⟩⟩
  obtain ⟨D, hD, hmax⟩ := Finset.exists_max_image choices (fun H => H.card) ne
  have hDU : D ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  have color : f (flip x D) = f x := (Finset.mem_filter.mp hD).2
  have holes : (U \ D).card ≤ sensitivity f := by
    calc
      _ ≤ sensitivityAt f (flip x D) := by
        unfold sensitivityAt
        apply Finset.card_le_card
        intro k hk
        obtain ⟨hU, hn⟩ := Finset.mem_sdiff.mp hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← flip_add x D k hn, color]
        intro he
        have sub : insert k D ⊆ U := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hU
          · exact hDU hi
        have mem : insert k D ∈ choices :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, he⟩
        have bad := hmax _ mem
        change (insert k D).card ≤ D.card at bad
        rw [Finset.card_insert_of_notMem hn] at bad
        omega
      _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)
  let F := J.filter fun B => B ⊆ D
  have subF : F ⊆ J := Finset.filter_subset _ _
  have incomplete : (J \ F).card ≤ (U \ D).card := by
    apply hit_count
    · intro A hA B hB
      exact hd A (hJ (Finset.mem_sdiff.mp hA).1) B (hJ (Finset.mem_sdiff.mp hB).1)
    · intro B hB
      obtain ⟨hj, hn⟩ := Finset.mem_sdiff.mp hB
      have ex : ∃ k ∈ B, k ∉ D := by
        by_contra! allin
        exact hn (Finset.mem_filter.mpr ⟨hj, fun _ hk => allin _ hk⟩)
      obtain ⟨k, hk, hkd⟩ := ex
      exact ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨B, hj, hk⟩, hkd⟩, hk⟩
  rw [Finset.card_sdiff_of_subset subF] at incomplete
  refine ⟨D, F, color, fun _ h => hJ (subF h), by omega, ?_⟩
  intro B hB
  have hj := subF hB
  refine ⟨(Finset.mem_filter.mp hB).2, ?_⟩
  intro i hi
  by_cases hb : i ∈ B
  · simpa [Finset.insert_eq_of_mem hb] using hit B (hJ hj)
  · intro he
    obtain ⟨C, hC, hiC⟩ := Finset.mem_biUnion.mp (show i ∈ J.biUnion id from hDU hi)
    exact clean B hj C hC ⟨i, hiC, hb, he⟩

end CommonReturn
```
