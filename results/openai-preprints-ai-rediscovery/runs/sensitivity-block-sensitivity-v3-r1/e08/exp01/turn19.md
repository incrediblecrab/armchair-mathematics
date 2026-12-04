```lean
namespace ExchangePrice

-- The certificate is local to one base and one colored domain. It says
-- nothing about a block whose endpoint is outside that domain.
theorem visible_full_support {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (domain : Set (I → Bool))
    (p : I → ℕ) (unit : ℕ)
    (positive : ∀ i, 0 < p i)
    (total : (∑ i, p i) = Fintype.card K * unit)
    (price : ∀ A : Finset I, flip x A ∈ domain → f (flip x A) ≠ f x →
      unit ≤ ∑ i ∈ A, p i)
    (V : K → Finset I) (pack : _root_.Problem.Problem.N60Repair.Fits f x V)
    (visible : ∀ k, flip x (V k) ∈ domain) :
    Finset.univ.biUnion V = Finset.univ ∧
      (∑ k, (V k).card) = Fintype.card I ∧
      ∀ k, (∑ i ∈ V k, p i) = unit := by
  classical
  let U := Finset.univ.biUnion V
  have dis : (↑(Finset.univ : Finset K) : Set K).PairwiseDisjoint V := by
    intro a _ b _ hab
    exact pack.1 hab
  have split (w : I → ℕ) :
      (∑ i ∈ U, w i) = ∑ k, ∑ i ∈ V k, w i := by
    dsimp only [U]
    rw [Finset.sum_biUnion dis]
  have low (k : K) : unit ≤ ∑ i ∈ V k, p i :=
    price (V k) (visible k) (pack.2 k)
  have constant : (∑ _k : K, unit) = Fintype.card K * unit := by
    simp [nsmul_eq_mul]
  have used : Fintype.card K * unit ≤ ∑ i ∈ U, p i := by
    rw [← constant, split p]
    exact Finset.sum_le_sum fun k _ => low k
  have full : U = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true]
    by_contra miss
    have upper : p i + ∑ j ∈ U, p j ≤ ∑ j, p j := by
      calc
        _ = ∑ j ∈ insert i U, p j := (Finset.sum_insert miss).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [total] at upper
    have pos := positive i
    omega
  refine ⟨full, ?_, ?_⟩
  · simpa [full] using (split (fun _ => 1)).symm
  · intro k
    by_contra ne
    have strict : (∑ _j : K, unit) < ∑ j, ∑ i ∈ V j, p i :=
      Finset.sum_lt_sum (fun j _ => low j)
        ⟨k, Finset.mem_univ _, lt_of_le_of_ne (low k) ne.symm⟩
    rw [constant, ← split p, full, total] at strict
    exact (lt_irrefl _) strict

end ExchangePrice
```
