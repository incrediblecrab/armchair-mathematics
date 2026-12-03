```lean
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

-- Choose an independent mask F(s) inside each block N(s), for example
-- N(s) ∩ N(w_s) with w_s adjacent to s. Accept u only if it passes
-- every incident mask. Only edges with disjoint blockers need repair;
-- E lists these surviving edges in one orientation each.
theorem thinning_masked_repair {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S R U : Finset V) (F : V → Set V) (E : Finset (V × V))
    (hS : G.IsIndepSet (S : Set V)) (hmax : S.card = G.indepNum)
    (hRS : R ⊆ S) (hdis : Disjoint U S)
    (hcover : ∀ u ∈ U, ∀ s ∈ S, G.Adj u s → s ∈ R)
    (hlocal : ∀ s ∈ R, G.IsIndepSet (F s))
    (hpass : ∀ u ∈ U, ∀ s ∈ R, G.Adj u s → u ∈ F s)
    (hedge : ∀ u ∈ U, ∀ v ∈ U, G.Adj u v →
      (∀ s ∈ S, ¬ (G.Adj u s ∧ G.Adj v s)) → (u,v) ∈ E ∨ (v,u) ∈ E) :
    U.card ≤ R.card + E.card := by
  classical
  let A := E.image Prod.fst
  let L := U \ A
  have hLU : L ⊆ U := Finset.sdiff_subset
  have hI : G.IsIndepSet (L : Set V) := by
    rw [SimpleGraph.isIndepSet_iff]
    intro u hu v hv huv he
    have hu' := hLU hu
    have hv' := hLU hv
    have hm (s : V) (hs : s ∈ S) : ¬ (G.Adj u s ∧ G.Adj v s) := by
      rintro ⟨hus, hvs⟩
      have hr := hcover u hu' s hs hus
      exact (G.isIndepSet_iff.mp (hlocal s hr))
        (hpass u hu' s hr hus) (hpass v hv' s hr hvs) huv he
    rcases hedge u hu' v hv' he hm with h | h
    · exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_image_of_mem Prod.fst h)
    · exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_image_of_mem Prod.fst h)
  have hc := thinning_exchange G S R L hS hmax hRS (hdis.mono_left hLU) hI
    (fun u hu => hcover u (hLU hu))
  have hsub : U ⊆ L ∪ A := by
    intro u hu
    by_cases h : u ∈ A
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu,h⟩)
  have ha : A.card ≤ E.card := Finset.card_image_le
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hc ha))

-- Two-blocker regime: m outside vertices, |S| = 2m/D. If at least
-- 3m/4 vertices can be given equal acceptance probability 4/D, and
-- uncovered-edge endpoints pass independently, mD/32 uncovered edges
-- cannot prevent an exchange.
theorem thinning_two_blocker_repair_budget {m D g e : ℝ}
    (hm : 0 < m) (hD : 0 < D) (hg : 3*m/4 ≤ g) (he : e ≤ m*D/32) :
    2*m/D + e*(4/D)^2 < g*(4/D) := by
  have h₁ := mul_le_mul_of_nonneg_right hg hD.le
  have h₂ := mul_pos hm hD
  field_simp [ne_of_gt hD]
  nlinarith only [h₁, he, h₂]
```
