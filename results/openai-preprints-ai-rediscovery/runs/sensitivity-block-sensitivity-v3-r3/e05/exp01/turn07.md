```lean
namespace WidthStages

def cut {I : Type} (score : (I → Bool) → ℕ) (t : ℕ) (x : I → Bool) : Bool :=
  decide (t < score x)

theorem crossing_budget (T : Finset ℕ) (u v c : ℕ)
    (hu : u ≤ v + c) (hv : v ≤ u + c) :
    (T.filter fun t => decide (t < u) ≠ decide (t < v)).card ≤ c := by
  classical
  have hs : (T.filter fun t => decide (t < u) ≠ decide (t < v)) ⊆
      Finset.Ico (min u v) (max u v) := by
    intro t ht
    have hn := (Finset.mem_filter.mp ht).2
    apply Finset.mem_Ico.mpr
    by_cases a : t < u <;> by_cases b : t < v <;> simp_all <;> omega
  have hh := Finset.card_le_card hs
  rw [Nat.card_Ico] at hh
  omega

theorem cut_sensitivity_budget {I : Type} [Fintype I]
    (T : Finset ℕ) (score : (I → Bool) → ℕ) (x : I → Bool) (c : I → ℕ)
    (lo : ∀ i, score x ≤ score (flip x {i}) + c i)
    (hi : ∀ i, score (flip x {i}) ≤ score x + c i) :
    (∑ t ∈ T, sensitivityAt (cut score t) x) ≤ ∑ i, c i := by
  classical
  let cross (i : I) := (T.filter fun t =>
    decide (t < score (flip x {i})) ≠ decide (t < score x)).card
  have hsum : (∑ t ∈ T, sensitivityAt (cut score t) x) = ∑ i, cross i := by
    simp only [sensitivityAt, cut, cross, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hsum]
  apply Finset.sum_le_sum
  intro i _
  exact crossing_budget T _ _ _ (hi i) (lo i)

theorem clipped_row_budget {I J : Type} [Fintype I] [Fintype J]
    (T : Finset ℕ) (S : (I × J → Bool) → ℕ) (x : I × J → Bool)
    (v : I → ℕ) (W K : ℕ)
    (hs : ∑ i, v i = S x)
    (loss : ∀ i j, S x ≤ S (flip x {(i,j)}) + v i)
    (gain : ∀ i j, S (flip x {(i,j)}) ≤ S x + (1 + K * v i))
    (cap : ∀ i, v i ≤ W) (hk : 1 ≤ K) :
    (∑ t ∈ T, sensitivityAt (cut (fun y => min (S y) W) t) x) ≤
      Fintype.card J * (Fintype.card I + K * (2 * W)) := by
  classical
  by_cases h : S x ≤ 2 * W
  · let c (z : I × J) := 1 + K * v z.1
    have hle (i : I) : v i ≤ K * v i := by
      simpa using Nat.mul_le_mul_right (v i) hk
    have a := cut_sensitivity_budget T (fun y => min (S y) W) x c
      (fun ⟨i,j⟩ => by
        dsimp [c]
        have := loss i j
        have := hle i
        omega)
      (fun ⟨i,j⟩ => by
        dsimp [c]
        have := gain i j
        omega)
    apply a.trans
    have e : (∑ z : I × J, c z) = Fintype.card J * (Fintype.card I + K * S x) := by
      rw [Fintype.sum_prod_type]
      simp only [c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
      simp
    rw [e]
    gcongr
  · have a := cut_sensitivity_budget T (fun y => min (S y) W) x (fun _ => 0)
      (fun ⟨i,j⟩ => by
        have := loss i j
        have := cap i
        dsimp
        omega)
      (fun ⟨i,j⟩ => by dsimp; omega)
    simpa using a.trans (show (∑ _z : I × J, (0 : ℕ)) ≤
      Fintype.card J * (Fintype.card I + K * (2 * W)) by simp)

end WidthStages
```
