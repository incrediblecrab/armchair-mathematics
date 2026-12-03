```lean
set_option pp.notation false in
#check fun (T : ℝ) => ∑ᶠ ρ ∈ nontrivialZerosUpTo T, zetaZeroOrder ρ

#check finsum_mem_def
#check Set.ncard_range_of_injective
#check Set.ncard_le_ncard

theorem finite_support_of_positive_finsum {α : Type*} {f : α → ℕ}
    (h : 0 < ∑ᶠ x, f x) : (Function.support f).Finite := by
  by_contra hn
  have hz : (∑ᶠ x, f x) = 0 := by exact?
  exact (ne_of_gt h) hz

theorem disjoint_witness_count {α : Type*} {k : ℕ} {S : Set α} (hS : S.Finite)
    {D : Fin k → Set α} (hd : Pairwise fun i j => Disjoint (D i) (D j))
    (hw : ∀ i, ∃ x ∈ D i, x ∈ S) : k ≤ S.ncard := by
  classical
  choose x hxD hxS using hw
  have hinj : Function.Injective x := by
    intro i j heq
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) (hxD i) (heq.symm ▸ hxD j)
  calc
    k = (Set.range x).ncard := by
      have hr : (Set.range x).ncard = Nat.card (Fin k) := by exact?
      simpa using hr.symm
    _ ≤ S.ncard := Set.ncard_le_ncard (by rintro _ ⟨i, rfl⟩; exact hxS i) hS
```
