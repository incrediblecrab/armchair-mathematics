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
    have hvn : v ∉ s := fun h => G.ne_of_adj ((mem_filter.mp hv).2 v h) rfl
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

def hit (v : V) (K : Finset V) : Prop := v ∈ K ∨ ∃ x ∈ K, G.Adj v x

instance (v : V) (K : Finset V) : Decidable (hit G v K) := by
  unfold hit
  infer_instance

theorem hit_iff {p : ℕ} {K : Finset V} (hK : G.IsNClique p K) (hp : 2 ≤ p) (v : V) :
    hit G v K ↔ 0 < (K.filter (G.Adj v)).card := by
  rw [Finset.card_pos]
  constructor
  · rintro (hv | ⟨x, hx, ha⟩)
    · have hpos : 0 < (K.erase v).card := by
        rw [card_erase_of_mem hv, hK.card_eq]; omega
      obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
      obtain ⟨hne,hx'⟩ := mem_erase.mp hx
      exact ⟨x,mem_filter.mpr ⟨hx', hK.isClique hv hx' hne.symm⟩⟩
    · exact ⟨x, mem_filter.mpr ⟨hx,ha⟩⟩
  · rintro ⟨x,hx⟩
    exact Or.inr ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

theorem at_most_two {K : Finset V} (hK : G.IsNClique 3 K)
    (hfree : G.CliqueFree 4) (v : V) : (K.filter (G.Adj v)).card ≤ 2 := by
  by_contra! h
  have heq : K.filter (G.Adj v) = K :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [hK.card_eq]; omega)
  have hext := hK.insert (a := v) (fun x hx =>
    (mem_filter.mp (heq.symm ▸ hx : x ∈ K.filter (G.Adj v))).2)
  exact hfree _ hext

theorem local_balance {p : ℕ} {K : Finset V} (hK : G.IsNClique p K)
    (hp : 2 ≤ p) (v : V) (hcap : (K.filter (G.Adj v)).card ≤ 2) :
    (if hit G v K then 1 else 0) +
      ((K.powersetCard 2).filter (fun e => ∀ x ∈ e, G.Adj v x)).card =
      (K.filter (G.Adj v)).card := by
  have heq : (K.powersetCard 2).filter (fun e => ∀ x ∈ e, G.Adj v x) =
      (K.filter (G.Adj v)).powersetCard 2 := by
    ext e
    simp only [mem_filter, mem_powersetCard, Finset.subset_iff, mem_filter]
    constructor
    · rintro ⟨⟨hs,hc⟩,ha⟩
      exact ⟨fun x hx => ⟨hs x hx,ha x hx⟩,hc⟩
    · rintro ⟨hs,hc⟩
      exact ⟨⟨fun x hx => (hs x hx).1,hc⟩,fun x hx => (hs x hx).2⟩
  simp only [heq, card_powersetCard, hit_iff G hK hp v]
  generalize (K.filter (G.Adj v)).card = m at *
  interval_cases m <;> decide

end RootDeletion
```
