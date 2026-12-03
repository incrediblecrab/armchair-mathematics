```lean
noncomputable def coreClosed {V : Type} (G : SimpleGraph V)
    (A I : Finset V) : Finset V := by
  classical
  exact A.filter fun x => x ∈ I ∨ ∃ y ∈ I, G.Adj y x

theorem mem_coreClosed {V : Type} {G : SimpleGraph V} {A I : Finset V} {x : V} :
    x ∈ coreClosed G A I ↔ x ∈ A ∧ (x ∈ I ∨ ∃ y ∈ I, G.Adj y x) := by
  classical
  simp [coreClosed]

theorem independent_expansion_core {V : Type} [Fintype V] (G : SimpleGraph V)
    (A : Finset V) (L : ℝ) (hL : 0 ≤ L) :
    ∃ U ⊆ A, ((A \ U).card : ℝ) ≤ L * G.indepNum ∧
      ∀ J : Finset V, J ⊆ U → J.Nonempty → G.IsIndepSet (J : Set V) →
        L * J.card < (coreClosed G U J).card := by
  classical
  let F := A.powerset.filter fun I =>
    G.IsIndepSet (I : Set V) ∧ ((coreClosed G A I).card : ℝ) ≤ L * I.card
  have he : (∅ : Finset V) ∈ F := by
    simp [F, coreClosed, SimpleGraph.isIndepSet_iff]
  obtain ⟨I, hI, hmax⟩ := F.exists_max_image Finset.card ⟨∅, he⟩
  have hi := (Finset.mem_filter.mp hI).2
  have hIA := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
  let B := coreClosed G A I
  let U := A \ B
  have hBA : B ⊆ A := fun _ hx => (mem_coreClosed.mp hx).1
  have hUA : U ⊆ A := fun _ hx => (Finset.mem_sdiff.mp hx).1
  have hrem : A \ U = B := by
    ext x
    simp only [U, Finset.mem_sdiff]
    tauto
  refine ⟨U, hUA, ?_, ?_⟩
  · rw [hrem]
    exact hi.2.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hi.1.card_le_indepNum) hL)
  intro J hJU hne hJ
  by_contra! hcheap
  have haway (x : V) (hx : x ∈ J) :
      x ∉ I ∧ ∀ y ∈ I, ¬ G.Adj y x := by
    have hu := Finset.mem_sdiff.mp (hJU hx)
    have hb : x ∉ coreClosed G A I := hu.2
    rw [mem_coreClosed] at hb
    exact ⟨fun h => hb ⟨hu.1, Or.inl h⟩,
      fun y hy ha => hb ⟨hu.1, Or.inr ⟨y, hy, ha⟩⟩⟩
  have hd : Disjoint I J := Finset.disjoint_left.mpr fun x hi' hj => (haway x hj).1 hi'
  have hind : G.IsIndepSet ((I ∪ J : Finset V) : Set V) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact (G.isIndepSet_iff.mp hi.1) hx hy hxy
    · exact (haway y hy).2 x hx
    · exact fun h => (haway x hx).2 y hy h.symm
    · exact (G.isIndepSet_iff.mp hJ) hx hy hxy
  have hsplit : coreClosed G A (I ∪ J) ⊆ B ∪ coreClosed G U J := by
    intro x hx
    by_cases hb : x ∈ B
    · exact Finset.mem_union_left _ hb
    apply Finset.mem_union_right
    obtain ⟨ha, hx'⟩ := mem_coreClosed.mp hx
    refine mem_coreClosed.mpr ⟨Finset.mem_sdiff.mpr ⟨ha, hb⟩, ?_⟩
    rcases hx' with hij | ⟨y, hy, hxy⟩
    · rcases Finset.mem_union.mp hij with hi' | hj
      · exact (hb (mem_coreClosed.mpr ⟨ha, Or.inl hi'⟩)).elim
      · exact Or.inl hj
    · rcases Finset.mem_union.mp hy with hi' | hj
      · exact (hb (mem_coreClosed.mpr ⟨ha, Or.inr ⟨y, hi', hxy⟩⟩)).elim
      · exact Or.inr ⟨y, hj, hxy⟩
  have hc : (coreClosed G A (I ∪ J)).card ≤ B.card + (coreClosed G U J).card :=
    (Finset.card_le_card hsplit).trans (Finset.card_union_le ..)
  have hcR : ((coreClosed G A (I ∪ J)).card : ℝ) ≤
      (B.card : ℝ) + ((coreClosed G U J).card : ℝ) := by exact_mod_cast hc
  have hlarge : I ∪ J ∈ F := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.union_subset hIA (hJU.trans hUA)), hind, ?_⟩
    rw [Finset.card_union_of_disjoint hd, Nat.cast_add, mul_add]
    exact hcR.trans (add_le_add hi.2 hcheap)
  have hh := hmax _ hlarge
  rw [Finset.card_union_of_disjoint hd] at hh
  have := Finset.card_pos.mpr hne
  omega
```
