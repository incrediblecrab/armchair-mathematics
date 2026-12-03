```lean
namespace MarkedLink

variable {V : Type} [DecidableEq V]

def Free (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y

private theorem free_union (G : SimpleGraph V) (a s : Finset V) :
    Free G (a ∪ s) ↔
      Free G a ∧ Free G s ∧ ∀ x ∈ s, ∀ y ∈ a, ¬ G.Adj x y := by
  simp only [Free, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun x hx y hy => h x (Or.inl hx) y (Or.inl hy),
      fun x hx y hy => h x (Or.inr hx) y (Or.inr hy),
      fun x hx y hy => h x (Or.inr hx) y (Or.inl hy)⟩
  · rintro ⟨ha, hs, hc⟩ x (hx | hx) y (hy | hy)
    · exact ha x hx y hy
    · exact fun h => hc y hy x hx h.symm
    · exact hc x hx y hy
    · exact hs x hx y hy

open Classical in
theorem local_lower_tail_count (G : SimpleGraph V) (v : V)
    (N a : Finset V) (t : ℕ)
    (hN : ∀ x ∈ N, G.Adj v x)
    (ha : Free G a) (hout : ∀ x ∈ a, ¬ G.Adj v x) :
    (((insert v N).powerset.filter fun s =>
      Free G (a ∪ s) ∧ (s.erase v).card ≤ t).card =
    1 + (((N.filter fun x => ∀ y ∈ a, ¬ G.Adj x y).powerset.filter
      fun j => Free G j ∧ j.card ≤ t).card := by
  classical
  let H := N.filter fun x => ∀ y ∈ a, ¬ G.Adj x y
  let F := H.powerset.filter fun j => Free G j ∧ j.card ≤ t
  have hsub : ∀ {s}, s ∈ F → s ⊆ H := by
    intro s hs
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
  have hvH : v ∉ H := by
    intro h
    exact G.loopless v (hN v (Finset.mem_filter.mp h).1)
  have hsingle : ({v} : Finset V) ∉ F := by
    intro h
    exact hvH (hsub h (by simp))
  have heq : ((insert v N).powerset.filter fun s =>
      Free G (a ∪ s) ∧ (s.erase v).card ≤ t) = insert {v} F := by
    ext s
    constructor
    · intro h
      obtain ⟨hpow, hfree, ht⟩ := Finset.mem_filter.mp h
      have hs := Finset.mem_powerset.mp hpow
      obtain ⟨_, hsi, hcross⟩ := (free_union G a s).mp hfree
      by_cases hv : v ∈ s
      · apply Finset.mem_insert.mpr
        left
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          rcases Finset.mem_insert.mp (hs hx) with he | hn
          · exact he
          · exact (hsi v hv x hx (hN x hn)).elim
        · rintro rfl
          exact hv
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_, hsi, ?_⟩
        · intro x hx
          apply Finset.mem_filter.mpr
          refine ⟨?_, hcross x hx⟩
          rcases Finset.mem_insert.mp (hs hx) with he | hn
          · exact (hv (he ▸ hx)).elim
          · exact hn
        · simpa [hv] using ht
    · intro h
      rcases Finset.mem_insert.mp h with he | hF
      · subst s
        apply Finset.mem_filter.mpr
        refine ⟨by simp, (free_union G a {v}).mpr ⟨ha, ?_, ?_⟩, by simp⟩
        · simp [Free]
        · simpa using hout
      · obtain ⟨_, hfree, ht⟩ := Finset.mem_filter.mp hF
        have hs := hsub hF
        have hv : v ∉ s := fun h => hvH (hs h)
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_,
          (free_union G a s).mpr ⟨ha, hfree, ?_⟩, ?_⟩
        · intro x hx
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mp (hs hx)).1
        · intro x hx
          exact (Finset.mem_filter.mp (hs hx)).2
        · simpa [hv] using ht
  change _ = 1 + F.card
  rw [heq]
  simp [hsingle, Nat.add_comm]

end MarkedLink
```
