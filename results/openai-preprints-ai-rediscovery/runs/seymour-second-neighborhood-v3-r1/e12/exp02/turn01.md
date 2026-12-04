```lean
namespace DeletionPartner

theorem residual_bound_le {V : Type} [Fintype V]
    (E : V → V → Prop) {f : V → V → ℚ} {y : V → ℚ}
    (hf : ∀ i j, 0 ≤ f i j) (hout : ∀ i, ∑ j, f i j ≤ y i)
    (hin : ∀ j, ∑ i, f i j ≤ y j) {u : ℚ} (hu : 0 ≤ u)
    (p : V → ℚ) (hp : ∀ i, 0 ≤ p i) :
    u * mass E f - (∑ i, y i * p i) ≤
      mass E (fun i j => f i j * max (u - min u (p i) - (p j - min u (p j))) 0) := by
  classical
  let a (i : V) := min u (p i)
  let b (i : V) := p i - a i
  let c (i j : V) := max (u - a i - b j) 0
  change _ ≤ mass E (fun i j => f i j * c i j)
  have ha (i : V) : 0 ≤ a i := le_min hu (hp i)
  have hb (i : V) : 0 ≤ b i := sub_nonneg.mpr (min_le_right _ _)
  have h₁ : (∑ i, ∑ j, f i j * a i) ≤ ∑ i, y i * a i := by
    simp_rw [← Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hout i) (ha i)
  have h₂ : (∑ i, ∑ j, f i j * b j) ≤ ∑ j, y j * b j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hin j) (hb j)
  have hcost : (∑ i, ∑ j, f i j * (a i + b j)) ≤ ∑ i, y i * p i := by
    calc
      _ = (∑ i, ∑ j, f i j * a i) + ∑ i, ∑ j, f i j * b j := by
        simp only [mul_add, Finset.sum_add_distrib]
      _ ≤ (∑ i, y i * a i) + ∑ i, y i * b i := add_le_add h₁ h₂
      _ = _ := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [b]
        ring
  apply sub_le_iff_le_add.mpr
  refine le_trans ?_ (add_le_add_left hcost _)
  unfold mass
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  by_cases h : E i j
  · simp only [if_pos h]
    have hle : u - a i - b j ≤ c i j := le_max_left _ _
    have hd : u ≤ c i j + (a i + b j) := by linarith
    calc
      u * f i j = f i j * u := mul_comm _ _
      _ ≤ f i j * (c i j + (a i + b j)) := mul_le_mul_of_nonneg_left hd (hf i j)
      _ = _ := by ring
  · simp only [if_neg h, mul_zero, zero_add]
    exact mul_nonneg (hf i j) (add_nonneg (ha i) (hb j))

end DeletionPartner
```
