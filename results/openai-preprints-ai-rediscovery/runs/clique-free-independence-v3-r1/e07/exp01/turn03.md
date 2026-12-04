```lean
namespace RootDeletion
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def through (p : ℕ) (s : Finset V) : ℕ :=
  ((G.cliqueFinset p).filter (fun K => s ⊆ K)).card

theorem extensions {p : ℕ} {s : Finset V} (hs : G.IsNClique p s) :
    (univ.filter (fun v => ∀ x ∈ s, G.Adj v x)).card = through G (p+1) s := by
  unfold through
  apply Finset.card_bij (fun v _ => insert v s)
  · intro v hv
    exact mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
      (hs.insert (mem_filter.mp hv).2), subset_insert _ _⟩
  · intro v hv w hw he
    have hvn : v ∉ s := fun h => G.loopless v ((mem_filter.mp hv).2 v h)
    have hmem : v ∈ insert w s := he ▸ mem_insert_self _ _
    exact (mem_insert.mp hmem).resolve_right hvn
  · intro K hK
    obtain ⟨hcl, hsub⟩ := mem_filter.mp hK
    have hK' := SimpleGraph.mem_cliqueFinset_iff.mp hcl
    have hdiff : (K \ s).card = 1 := by
      rw [card_sdiff_of_subset hsub, hK'.card_eq, hs.card_eq]; omega
    obtain ⟨v,hv⟩ := card_eq_one.mp hdiff
    have hvs : v ∈ K \ s := hv ▸ mem_singleton_self _
    obtain ⟨hvK,hvn⟩ := mem_sdiff.mp hvs
    refine ⟨v, mem_filter.mpr ⟨mem_univ _, fun x hx =>
      hK'.isClique hvK (hsub hx) (fun h => hvn (h ▸ hx))⟩, ?_⟩
    simpa [hv] using sdiff_union_of_subset hsub

theorem sum_filter_swap {α β : Type*} (s : Finset α) (t : Finset β)
    (R : α → β → Prop) [DecidableRel R] :
    ∑ a ∈ s, (t.filter (R a)).card =
      ∑ b ∈ t, (s.filter (fun a => R a b)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem through_edge_vertex (x : V) : through G 2 {x} = G.degree x := by
  have hs : G.IsNClique 1 {x} := by
    rw [G.isNClique_iff]; simp
  rw [← extensions G hs, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext v
  simp [G.adj_comm v x]

theorem through_same {p : ℕ} {s : Finset V} (hs : G.IsNClique p s) :
    through G p s = 1 := by
  apply card_eq_one.mpr
  refine ⟨s, ?_⟩
  ext K
  simp only [mem_filter, SimpleGraph.mem_cliqueFinset_iff, mem_singleton]
  constructor
  · rintro ⟨h,hh⟩
    exact (eq_of_subset_of_card_le hh (by rw [h.card_eq, hs.card_eq])).symm
  · rintro rfl
    exact ⟨hs, Subset.rfl⟩

end RootDeletion
```
