```lean
namespace HallRouting

variable {V : Type} [Fintype V] [DecidableEq V]

theorem token_routing (N : V → Finset V) (a b : V → ℕ)
    (cut : ∀ s : Finset V, s.sum a ≤ (s.biUnion N).sum b)
    (total : (∑ i, a i) = ∑ j, b j) :
    ∃ e : (Σ i : V, Fin (a i)) ≃ (Σ j : V, Fin (b j)),
      ∀ p, (e p).1 ∈ N p.1 := by
  classical
  let X := Σ i : V, Fin (a i)
  let Y := Σ j : V, Fin (b j)
  let blocks (w : V → ℕ) (s : Finset V) : Finset (Σ i : V, Fin (w i)) :=
    s.sigma fun _ => Finset.univ
  have memB (w : V → ℕ) (s : Finset V) (z : Σ i : V, Fin (w i)) :
      z ∈ blocks w s ↔ z.1 ∈ s := by simp [blocks]
  have count (w : V → ℕ) (s : Finset V) : (blocks w s).card = s.sum w := by
    simp [blocks, Finset.card_sigma]
  let T (p : X) : Finset Y := blocks b (N p.1)
  have hall (s : Finset X) : s.card ≤ (s.biUnion T).card := by
    let I : Finset V := s.image fun p => p.1
    have owners : s ⊆ blocks a I := by
      intro p hp
      exact (memB a I p).mpr (Finset.mem_image_of_mem _ hp)
    have ends : blocks b (I.biUnion N) ⊆ s.biUnion T := by
      intro z hz
      obtain ⟨i, hi, hiz⟩ := Finset.mem_biUnion.mp ((memB b _ z).mp hz)
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_biUnion.mpr ⟨p, hp, (memB b _ z).mpr hiz⟩
    calc
      s.card ≤ (blocks a I).card := Finset.card_le_card owners
      _ = I.sum a := count a I
      _ ≤ (I.biUnion N).sum b := cut I
      _ = (blocks b (I.biUnion N)).card := (count b _).symm
      _ ≤ (s.biUnion T).card := Finset.card_le_card ends
  have match_exists : ∃ f : X → Y, Function.Injective f ∧ ∀ p, f p ∈ T p := by
    first
    | exact (Finset.all_card_le_biUnion_card_iff_existsInjective T).mp hall
    | exact (Finset.all_card_le_biUnion_card_iff_exists_injective T).mp hall
    | exact?
  obtain ⟨f, hf, hedges⟩ := match_exists
  have hc : Fintype.card X = Fintype.card Y := by
    simpa [X, Y, Fintype.card_sigma] using total
  have heq : Finset.univ.image f = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Finset.card_image_of_injective _ hf, hc]
  have hsur : Function.Surjective f := by
    intro z
    have hz : z ∈ Finset.univ.image f := by rw [heq]; exact Finset.mem_univ z
    simpa using hz
  exact ⟨Equiv.ofBijective f ⟨hf, hsur⟩, fun p => (memB b _ _).mp (hedges p)⟩

theorem routing_of_pruning (F : Finset V) (N : V → Finset V) (a b w : V → ℕ)
    (outside : ∀ u, u ∉ F → a u = 0)
    (supply : ∀ u ∈ F, a u ≤ 2 * w u)
    (prune : ∀ U : Finset V, U ⊆ F → U ≠ F →
      (∑ u ∈ U, 2 * w u) ≤ (U.biUnion N).sum b)
    (full : F.sum a = (F.biUnion N).sum b)
    (total : (∑ i, a i) = ∑ j, b j) :
    ∃ e : (Σ i : V, Fin (a i)) ≃ (Σ j : V, Fin (b j)),
      ∀ p, (e p).1 ∈ N p.1 := by
  apply token_routing N a b _ total
  intro s
  have shrink : (s ∩ F).sum a = s.sum a := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hi hnot
    exact outside i (fun h => hnot (Finset.mem_inter.mpr ⟨hi, h⟩))
  have sub : (s ∩ F).biUnion N ⊆ s.biUnion N := by
    intro z hz
    obtain ⟨i, hi, hiz⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_biUnion.mpr ⟨i, (Finset.mem_inter.mp hi).1, hiz⟩
  rw [← shrink]
  calc
    (s ∩ F).sum a ≤ ((s ∩ F).biUnion N).sum b := by
      by_cases he : s ∩ F = F
      · rw [he]
        exact full.le
      · exact (Finset.sum_le_sum (fun i hi => supply i (Finset.mem_inter.mp hi).2)).trans
          (prune _ Finset.inter_subset_right he)
    _ ≤ (s.biUnion N).sum b :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => Nat.zero_le (b i))

end HallRouting
```
