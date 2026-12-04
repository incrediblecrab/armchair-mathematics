```lean
open scoped BigOperators

/-- After trimming vertices with many blockers, every edge of a K₄-free graph
has a book with private leaves in the maximum independent set. The selected
pages also cover every blocker of the full book not adjacent to the spine. -/
set_option maxHeartbeats 1600000 in
theorem private_leaf_book_kernel
    {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (I U : Finset V) (K D : ℕ)
    (h4 : G.CliqueFree 4)
    (hI : (I : Set V).Pairwise (fun a b => ¬ G.Adj a b))
    (hmax : ∀ B : Finset V, (B : Set V).Pairwise (fun a b => ¬ G.Adj a b) →
      B.card ≤ I.card)
    (hD : ∀ i ∈ I, (U.filter (fun y => G.Adj y i)).card ≤ D) :
    ∃ W ⊆ U \ I, ((U \ I) \ W).card * (K + 1) ≤ I.card * D ∧
      ∀ u ∈ W, ∀ v ∈ W, G.Adj u v →
        let S := W.filter (fun y => G.Adj u y ∧ G.Adj v y)
        ∃ A ⊆ S, S.card ≤ (2 + A.card) * K ∧
          (∀ a ∈ A, ∃ i ∈ I, ¬ G.Adj u i ∧ ¬ G.Adj v i ∧ G.Adj a i ∧
            ∀ b ∈ A, b ≠ a → ¬ G.Adj b i) ∧
          ∀ i ∈ I, (∃ y ∈ S, G.Adj y i) →
            G.Adj u i ∨ G.Adj v i ∨ ∃ a ∈ A, G.Adj a i := by
  classical
  let W := (U \ I).filter (fun y => (I.filter (G.Adj y)).card ≤ K)
  let X := (U \ I) \ W
  have hW : W ⊆ U \ I := Finset.filter_subset _ _
  have small {y : V} (hy : y ∈ W) : (I.filter (G.Adj y)).card ≤ K :=
    (Finset.mem_filter.mp hy).2
  have heavy {y : V} (hy : y ∈ X) : K + 1 ≤ (I.filter (G.Adj y)).card := by
    obtain ⟨hyU, hn⟩ := Finset.mem_sdiff.mp hy
    by_contra! h
    exact hn (Finset.mem_filter.mpr ⟨hyU, by omega⟩)
  refine ⟨W, hW, ?_, ?_⟩
  · change X.card * (K + 1) ≤ I.card * D
    calc
      _ = ∑ _y ∈ X, (K + 1) := by simp
      _ ≤ ∑ y ∈ X, (I.filter (G.Adj y)).card :=
        Finset.sum_le_sum fun _ hy => heavy hy
      _ = ∑ i ∈ I, (X.filter (fun y => G.Adj y i)).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      _ ≤ ∑ _i ∈ I, D := by
        apply Finset.sum_le_sum
        intro i hi
        apply le_trans (Finset.card_le_card ?_) (hD i hi)
        intro y hy
        obtain ⟨hyX, hyi⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyX).1).1, hyi⟩
      _ = _ := by simp
  · intro u hu v hv huv
    let S := W.filter (fun y => G.Adj u y ∧ G.Adj v y)
    have hSW : S ⊆ W := Finset.filter_subset _ _
    have hs : (S : Set V).Pairwise (fun a b => ¬ G.Adj a b) := by
      intro a ha b hb hab hadj
      obtain ⟨_, hua, hva⟩ := Finset.mem_filter.mp ha
      obtain ⟨_, hub, hvb⟩ := Finset.mem_filter.mp hb
      have hc : G.IsClique (({u, v, a, b} : Finset V) : Set V) := by
        intro x hx z hz hxz
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hz
        rcases hx with hx | hx | hx | hx <;>
          rcases hz with hz | hz | hz | hz <;> subst x <;> subst z <;>
          first | contradiction | assumption | exact huv.symm | exact hua.symm |
            exact hva.symm | exact hub.symm | exact hvb.symm | exact hadj.symm
      have hcard : ({u, v, a, b} : Finset V).card = 4 := by
        simp [huv.ne, hua.ne, hub.ne, hva.ne, hvb.ne, hab]
      exact h4 _ ⟨hc, hcard⟩
    let N := I.filter (fun i => ∃ y ∈ S, G.Adj y i)
    have hNI : N ⊆ I := Finset.filter_subset _ _
    have far {y i : V} (hy : y ∈ S) (hi : i ∈ I \ N) : ¬ G.Adj y i :=
      fun h => (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, y, hy, h⟩)
    have hd : Disjoint S (I \ N) := Finset.disjoint_left.mpr
      fun _ hy hi => (Finset.mem_sdiff.mp (hW (hSW hy))).2 (Finset.mem_sdiff.mp hi).1
    have hsize : S.card ≤ N.card := by
      have h := hmax (S ∪ (I \ N)) (by
        intro x hx y hy hne
        rcases Finset.mem_union.mp hx with hx | hx <;>
          rcases Finset.mem_union.mp hy with hy | hy
        · exact hs hx hy hne
        · exact far hx hy
        · exact fun hxy => far hy hx hxy.symm
        · exact hI (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hne)
      rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hNI] at h
      have := Finset.card_le_card hNI
      omega
    let J := I.filter (fun i => ¬ G.Adj u i ∧ ¬ G.Adj v i)
    let F (B : Finset V) := J.filter (fun i => ∃ a ∈ B, G.Adj a i)
    have ex : ∃ n : ℕ, ∃ B ⊆ S, B.card = n ∧ F S ⊆ F B :=
      ⟨S.card, S, fun _ h => h, rfl, fun _ h => h⟩
    obtain ⟨A, hAS, hAc, hcov⟩ := Nat.find_spec ex
    have cover (i : V) (hi : i ∈ I) (hn : ∃ y ∈ S, G.Adj y i) :
        G.Adj u i ∨ G.Adj v i ∨ ∃ a ∈ A, G.Adj a i := by
      by_cases hui : G.Adj u i
      · exact Or.inl hui
      by_cases hvi : G.Adj v i
      · exact Or.inr (Or.inl hvi)
      have hiS : i ∈ F S :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi, hui, hvi⟩, hn⟩
      exact Or.inr (Or.inr (Finset.mem_filter.mp (hcov hiS)).2)
    refine ⟨A, hAS, ?_, ?_, cover⟩
    · let B (y : V) := I.filter (G.Adj y)
      have hsub : N ⊆ (B u ∪ B v) ∪ A.biUnion B := by
        intro i hi
        obtain ⟨hiI, hin⟩ := Finset.mem_filter.mp hi
        rcases cover i hiI hin with hui | hvi | ⟨a, ha, hai⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI, hui⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiI, hvi⟩))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨hiI, hai⟩⟩)
      have hsum : (A.biUnion B).card ≤ A.card * K := calc
        _ ≤ ∑ a ∈ A, (B a).card := by first | exact Finset.card_biUnion_le | apply Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ A, K := Finset.sum_le_sum fun _ ha => small (hSW (hAS ha))
        _ = _ := by simp
      have h := hsize.trans (Finset.card_le_card hsub)
      have h₁ := Finset.card_union_le (B u ∪ B v) (A.biUnion B)
      have h₂ := Finset.card_union_le (B u) (B v)
      have hu' : (B u).card ≤ K := small hu
      have hv' : (B v).card ≤ K := small hv
      rw [Nat.add_mul]
      omega
    · intro a ha
      have hn : ¬ F S ⊆ F (A.erase a) := by
        intro hh
        have hmin := Nat.find_min' ex
          (show ∃ B ⊆ S, B.card = (A.erase a).card ∧ F S ⊆ F B from
            ⟨A.erase a, fun _ h => hAS (Finset.mem_erase.mp h).2, rfl, hh⟩)
        have hp := Finset.card_pos.mpr ⟨a, ha⟩
        have he := Finset.card_erase_of_mem ha
        omega
      obtain ⟨i, hiS, hnot⟩ : ∃ i ∈ F S, i ∉ F (A.erase a) := by
        by_contra! hall
        exact hn (fun i hi => hall i hi)
      obtain ⟨hiJ, c, hc, hci⟩ := Finset.mem_filter.mp (hcov hiS)
      have unique (b : V) (hb : b ∈ A) (hne : b ≠ a) : ¬ G.Adj b i :=
        fun hbi => hnot (Finset.mem_filter.mpr
          ⟨hiJ, b, Finset.mem_erase.mpr ⟨hne, hb⟩, hbi⟩)
      have hca : c = a := by
        by_contra hne
        exact unique c hc hne hci
      obtain ⟨hiI, hui, hvi⟩ := Finset.mem_filter.mp hiJ
      exact ⟨i, hiI, hui, hvi, hca ▸ hci, unique⟩
```
