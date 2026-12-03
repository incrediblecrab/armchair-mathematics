```lean
namespace BlockInterface

open _root_.Problem.Problem

theorem lift {I W : Type} [Fintype I] [Fintype W]
    (Q : I → I → Prop) (R : W → W → Prop) (p : W → I)
    (q : I → ℚ) (z : I → W → ℚ)
    (hq : ∀ i, 0 ≤ q i) (hqpos : ∃ i, 0 < q i)
    (hz : ∀ i a, 0 ≤ z i a) (hzpos : ∀ i, ∃ a, 0 < z i a)
    (hQ : ∀ j, (∑ i, q i * (signedNeighbor Q i j : ℚ)) ≤ 0)
    (hrow : ∀ i b, (∑ a, z i a * (signedNeighbor R a b : ℚ)) ≤
      (signedNeighbor Q i (p b) : ℚ)) :
    ∃ y : W → ℚ, (∀ a, 0 ≤ y a) ∧ (∃ a, 0 < y a) ∧
      ∀ b, (∑ a, y a * (signedNeighbor R a b : ℚ)) ≤ 0 := by
  classical
  refine ⟨fun a => ∑ i, q i * z i a,
    fun a => Finset.sum_nonneg (fun i _ => mul_nonneg (hq i) (hz i a)), ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hqpos
    obtain ⟨a, ha⟩ := hzpos i
    exact ⟨a, Finset.sum_pos' (fun j _ => mul_nonneg (hq j) (hz j a))
      ⟨i, Finset.mem_univ _, mul_pos hi ha⟩⟩
  · intro b
    calc
      (∑ a, (∑ i, q i * z i a) * (signedNeighbor R a b : ℚ)) =
          ∑ i, ∑ a, (q i * z i a) * (signedNeighbor R a b : ℚ) := by
            simp only [Finset.sum_mul]
            rw [Finset.sum_comm]
      _ = ∑ i, q i * (∑ a, z i a * (signedNeighbor R a b : ℚ)) := by
            simp only [Finset.mul_sum, mul_assoc]
      _ ≤ ∑ i, q i * (signedNeighbor Q i (p b) : ℚ) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hrow i b) (hq i))
      _ ≤ 0 := hQ (p b)

theorem weighted_witness {W : Type} [Fintype W]
    (R : W → W → Prop) (y : W → ℚ) (hy : ∀ a, 0 ≤ y a)
    (hpos : ∃ a, 0 < y a)
    (hd : ∀ b, (∑ a, y a * (signedNeighbor R a b : ℚ)) ≤ 0)
    (x : W → ℚ) (hx : ∀ b, 0 ≤ x b) :
    ∃ a, (∑ b, (signedNeighbor R a b : ℚ) * x b) ≤ 0 := by
  classical
  by_contra! h
  obtain ⟨a, ha⟩ := hpos
  have hp : 0 < ∑ i, y i * (∑ b, (signedNeighbor R i b : ℚ) * x b) :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hy i) (h i).le)
      ⟨a, Finset.mem_univ _, mul_pos ha (h a)⟩
  simp_rw [Finset.mul_sum, ← mul_assoc] at hp
  rw [Finset.sum_comm] at hp
  simp_rw [← Finset.sum_mul] at hp
  exact (not_lt_of_ge (Finset.sum_nonpos (fun b _ => mul_nonpos_of_nonpos_of_nonneg
    (hd b) (hx b)))) hp

open scoped Classical in
theorem route_of_missing {W : Type} (R : W → W → Prop)
    (a b : W) (H : Finset W)
    (hm : (H.filter (fun c => ¬ R a c)).card +
      (H.filter (fun c => ¬ R c b)).card < H.card) :
    ∃ c ∈ H, R a c ∧ R c b := by
  classical
  by_contra hn
  have hs : H ⊆ H.filter (fun c => ¬ R a c) ∪ H.filter (fun c => ¬ R c b) := by
    intro c hc
    by_cases hac : R a c
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨hc, fun hcb => hn ⟨c, hc, hac, hcb⟩⟩))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hc, hac⟩))
  exact (Nat.not_le_of_lt hm)
    ((Finset.card_le_card hs).trans (Finset.card_union_le _ _))

end BlockInterface
```
