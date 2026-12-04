```lean
/-- In a triangle-free link of a `K₄`-free graph, an independent blocker set `B`
has the following hereditary capacity bound. After restricting to children whose
blockers all lie in `S ⊆ B`, their total blocker incidence is at most
`|S| (a - |B| + |S|)`, where `a` bounds independence in the link. In particular,
if `B` is maximum in the link, the bound is `|S|²` for every `S` simultaneously. -/
theorem hereditary_book_capacity {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h4 : G.CliqueFree 4)
    (x : V) (H B S U : Finset V) (a : ℕ)
    (hH : ∀ y ∈ H, G.Adj x y) (hB : B ⊆ H) (hS : S ⊆ B) (hU : U ⊆ H)
    (hI : ∀ b ∈ B, ∀ t ∈ B, ¬ G.Adj b t)
    (hav : ∀ u ∈ U, ∀ t ∈ B, G.Adj u t → t ∈ S)
    (ha : ∀ T : Finset V, T ⊆ H →
      (∀ y ∈ T, ∀ z ∈ T, ¬ G.Adj y z) → T.card ≤ a) :
    ∑ u ∈ U, (S.filter (G.Adj u)).card ≤ S.card * (a - (B.card - S.card)) := by
  classical
  have adj_ne : ∀ {i j : V}, G.Adj i j → i ≠ j := by
    rintro i j e rfl
    simpa using e
  have book : ∀ {b y z : V}, G.Adj x b → G.Adj x y → G.Adj x z →
      G.Adj b y → G.Adj b z → ¬ G.Adj y z := by
    intro b y z exb exy exz eby ebz eyz
    apply h4 ({x, b, y, z} : Finset V)
    constructor
    · intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl | rfl <;>
        rcases hj with rfl | rfl | rfl | rfl <;>
        first | contradiction | assumption | solve_by_elim [G.symm]
    · simp [adj_ne exb, adj_ne exy, adj_ne exz, adj_ne eby, adj_ne ebz, adj_ne eyz]
  let W (b : V) := U.filter (fun u => G.Adj u b)
  have cap (b : V) (hb : b ∈ S) : (W b).card ≤ a - (B.card - S.card) := by
    have hw {u : V} (hu : u ∈ W b) : u ∈ U ∧ G.Adj u b := Finset.mem_filter.mp hu
    have hd : Disjoint (W b) (B \ S) := by
      apply Finset.disjoint_left.mpr
      intro u hu ht
      exact hI u (Finset.mem_sdiff.mp ht).1 b (hS hb) (hw hu).2
    have sub : W b ∪ (B \ S) ⊆ H := by
      intro u hu
      rcases Finset.mem_union.mp hu with h | h
      · exact hU (hw h).1
      · exact hB (Finset.mem_sdiff.mp h).1
    have bound := ha _ sub (by
      intro y hy z hz
      rcases Finset.mem_union.mp hy with hy | hy <;>
        rcases Finset.mem_union.mp hz with hz | hz
      · exact book (hH _ (hB (hS hb))) (hH _ (hU (hw hy).1)) (hH _ (hU (hw hz).1))
          (G.symm (hw hy).2) (G.symm (hw hz).2)
      · intro e
        exact (Finset.mem_sdiff.mp hz).2 (hav y (hw hy).1 z (Finset.mem_sdiff.mp hz).1 e)
      · intro e
        exact (Finset.mem_sdiff.mp hy).2
          (hav z (hw hz).1 y (Finset.mem_sdiff.mp hy).1 (G.symm e))
      · exact hI y (Finset.mem_sdiff.mp hy).1 z (Finset.mem_sdiff.mp hz).1)
    rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hS] at bound
    omega
  have count (T : Finset V) (p : V → Prop) [DecidablePred p] :
      (T.filter p).card = ∑ t ∈ T, (if p t then 1 else 0 : ℕ) := by
    first
    | simpa only [Finset.sum_boole]
    | rw [← Finset.sum_filter]; simp
  calc
    ∑ u ∈ U, (S.filter (G.Adj u)).card =
        ∑ u ∈ U, ∑ b ∈ S, (if G.Adj u b then 1 else 0 : ℕ) :=
      Finset.sum_congr rfl fun u _ => count S (G.Adj u)
    _ = ∑ b ∈ S, ∑ u ∈ U, (if G.Adj u b then 1 else 0 : ℕ) := Finset.sum_comm
    _ = ∑ b ∈ S, (W b).card :=
      Finset.sum_congr rfl fun b _ => (count U (fun u => G.Adj u b)).symm
    _ ≤ ∑ _b ∈ S, (a - (B.card - S.card)) := Finset.sum_le_sum cap
    _ = _ := by simp
```
