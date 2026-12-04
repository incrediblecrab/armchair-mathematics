```lean
namespace WidthStages

def cut {I : Type} (score : (I → Bool) → ℕ) (t : ℕ) (x : I → Bool) : Bool :=
  decide (t < score x)

theorem crossing_budget (T : Finset ℕ) (u v c : ℕ)
    (hu : u ≤ v + c) (hv : v ≤ u + c) :
    (T.filter fun t => decide (t < u) ≠ decide (t < v)).card ≤ c := by
  classical
  by_cases h : u ≤ v
  · have hs : (T.filter fun t => decide (t < u) ≠ decide (t < v)) ⊆
        Finset.Ico u v := by
      intro t ht
      have hn := (Finset.mem_filter.mp ht).2
      apply Finset.mem_Ico.mpr
      by_cases a : t < u
      · simp [a, a.trans_le h] at hn
      · by_cases b : t < v
        · exact ⟨by omega, b⟩
        · simp [a,b] at hn
    have hh := Finset.card_le_card hs
    rw [Nat.card_Ico] at hh
    omega
  · have hs : (T.filter fun t => decide (t < u) ≠ decide (t < v)) ⊆
        Finset.Ico v u := by
      intro t ht
      have hn := (Finset.mem_filter.mp ht).2
      apply Finset.mem_Ico.mpr
      by_cases a : t < v
      · have b : t < u := by omega
        simp [a,b] at hn
      · by_cases b : t < u
        · exact ⟨by omega, b⟩
        · simp [a,b] at hn
    have hh := Finset.card_le_card hs
    rw [Nat.card_Ico] at hh
    omega

theorem cut_sensitivity_budget {I : Type} [Fintype I]
    (T : Finset ℕ) (score : (I → Bool) → ℕ) (x : I → Bool) (c : I → ℕ)
    (lo : ∀ i, score x ≤ score (flip x {i}) + c i)
    (hi : ∀ i, score (flip x {i}) ≤ score x + c i) :
    (∑ t ∈ T, sensitivityAt (cut score t) x) ≤ ∑ i, c i := by
  classical
  calc
    (∑ t ∈ T, sensitivityAt (cut score t) x) =
        ∑ i : I, (T.filter fun t =>
          decide (t < score (flip x {i})) ≠ decide (t < score x)).card := by
      simp only [sensitivityAt, cut, Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      crossing_budget T _ _ _ (hi i) (lo i)

end WidthStages
```
