```lean
theorem thinning_common_indep {V : Type*} (G : SimpleGraph V)
    (hfree : G.CliqueFree 4) {a b : V} (hab : G.Adj a b) :
    G.IsIndepSet (G.commonNeighbors a b) := by
  classical
  rw [SimpleGraph.isIndepSet_iff]
  intro u hu v hv huv he
  have hau : G.Adj a u := hu.1
  have hbu : G.Adj b u := hu.2
  have hav : G.Adj a v := hv.1
  have hbv : G.Adj b v := hv.2
  have h₂ : G.IsClique ({u, v} : Set V) :=
    SimpleGraph.isClique_pair.mpr (fun _ => he)
  have h₃ := h₂.insert (a := b) (by
    intro x hx _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hbu
    · exact hbv)
  have h₄ := h₃.insert (a := a) (by
    intro x hx _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hab
    · exact hau
    · exact hav)
  apply hfree {a, b, u, v}
  refine ⟨?_, ?_⟩
  · simpa only [Finset.coe_insert, Finset.coe_singleton] using h₄
  · have ha : a ∉ ({b, u, v} : Finset V) := by simp [hab.ne, hau.ne, hav.ne]
    have hb : b ∉ ({u, v} : Finset V) := by simp [hbu.ne, hbv.ne]
    simp [ha, hb, huv]

theorem thinning_exchange {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S R U : Finset V) (hS : G.IsIndepSet (S : Set V))
    (hmax : S.card = G.indepNum) (hRS : R ⊆ S) (hdis : Disjoint U S)
    (hU : G.IsIndepSet (U : Set V))
    (hcover : ∀ u ∈ U, ∀ s ∈ S, G.Adj u s → s ∈ R) :
    U.card ≤ R.card := by
  classical
  have hnew : G.IsIndepSet (↑((S \ R) ∪ U) : Set V) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro x hx y hy hxy
    change x ∈ (S \ R) ∪ U at hx
    change y ∈ (S \ R) ∪ U at hy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact (G.isIndepSet_iff.mp hS) (Finset.mem_sdiff.mp hx).1
        (Finset.mem_sdiff.mp hy).1 hxy
    · exact fun he => (Finset.mem_sdiff.mp hx).2
        (hcover y hy x (Finset.mem_sdiff.mp hx).1 he.symm)
    · exact fun he => (Finset.mem_sdiff.mp hy).2
        (hcover x hx y (Finset.mem_sdiff.mp hy).1 he)
    · exact (G.isIndepSet_iff.mp hU) hx hy hxy
  have hc := hnew.card_le_indepNum
  rw [← hmax, Finset.card_union_of_disjoint (hdis.symm.mono_left Finset.sdiff_subset),
    Finset.card_sdiff_of_subset hRS] at hc
  have := Finset.card_le_card hRS
  omega

-- For R = B_v and U the neighbors u with B_u ⊆ B_v, this bounds
-- the total overlap incidence of all edges with no new blocker.
theorem thinning_covered_incidence {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : G.CliqueFree 4)
    (S R U : Finset V) (v : V) (hS : G.IsIndepSet (S : Set V))
    (hmax : S.card = G.indepNum) (hRS : R ⊆ S) (hdis : Disjoint U S)
    (hvR : ∀ s ∈ R, G.Adj v s) (hvU : ∀ u ∈ U, G.Adj v u)
    (hcover : ∀ u ∈ U, ∀ s ∈ S, G.Adj u s → s ∈ R) :
    (∑ s ∈ R, (U.filter (G.Adj s)).card) ≤ R.card ^ 2 := by
  classical
  calc
    _ ≤ ∑ _s ∈ R, R.card := by
      apply Finset.sum_le_sum
      intro s hs
      let F := U.filter (G.Adj s)
      have hFU : F ⊆ U := Finset.filter_subset _ _
      have hcommon : ∀ u ∈ F, u ∈ G.commonNeighbors v s := by
        intro u hu
        exact ⟨hvU u (hFU hu), (Finset.mem_filter.mp hu).2⟩
      have hI := G.isIndepSet_iff.mp (thinning_common_indep G hfree (hvR s hs))
      apply thinning_exchange G S R F hS hmax hRS (hdis.mono_left hFU)
      · exact G.isIndepSet_iff.mpr (fun x hx y hy hxy =>
          hI (hcommon x hx) (hcommon y hy) hxy)
      · exact fun u hu => hcover u (hFU hu)
    _ = _ := by simp [pow_two]
```
