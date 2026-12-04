```lean
-- A quantitative integer-rounding bound for the cost after dummy padding.
-- x,y,z are matched at the same quantile: x is the original weight, y is
-- the reflected weight, and z is the weight after a randomized integer
-- shift with the same mean as y. Stochastic ordering places z in the band.
private theorem pair_band_point (m k x y z : ℤ)
    (hm : 0 ≤ m) (hk : -m ≤ k) (hk' : k ≤ m)
    (hd : -m ≤ y-x) (hd' : y-x ≤ m)
    (hz : x+k ≤ z) (hz' : z ≤ x+k+1) :
    0 ≤ (y-x-k)*(y-x-k-1) ∧
      (y-x-k)*(y-x-k-1) ≤ (2*m+1)*|y-z| := by
  let a := y-x-k
  change 0 ≤ a*(a-1) ∧ a*(a-1) ≤ (2*m+1)*|y-z|
  by_cases ha : a ≤ 0
  · have h₁ : 0 ≤ -a := by omega
    have h₂ : 0 ≤ 1-a := by omega
    have h₃ : 1-a ≤ 2*m+1 := by dsimp [a]; omega
    have h₄ : -a ≤ |y-z| := by
      have hh := neg_le_abs (y-z)
      dsimp [a]
      omega
    have hl := mul_nonneg h₂ h₁
    have hu := mul_le_mul h₃ h₄ h₁ (by omega : 0 ≤ 2*m+1)
    constructor <;> nlinarith only [hl, hu]
  · have h₁ : 0 ≤ a-1 := by omega
    have h₂ : 0 ≤ a := by omega
    have h₃ : a ≤ 2*m+1 := by dsimp [a]; omega
    have h₄ : a-1 ≤ |y-z| := by
      have hh := le_abs_self (y-z)
      dsimp [a]
      omega
    exact ⟨mul_nonneg h₂ h₁, mul_le_mul h₃ h₄ h₁ (by omega)⟩

theorem pair_integer_transport_band {ι : Type*} [Fintype ι]
    (m k : ℤ) (x y z : ι → ℤ)
    (hm : 0 ≤ m) (hk : -m ≤ k) (hk' : k ≤ m)
    (hd : ∀ i, -m ≤ y i-x i) (hd' : ∀ i, y i-x i ≤ m)
    (hz : ∀ i, x i+k ≤ z i) (hz' : ∀ i, z i ≤ x i+k+1) :
    let E := (∑ i, (y i-x i)^2) -
      ((2*k+1)*(∑ i, (y i-x i)) - (Fintype.card ι : ℤ)*k*(k+1))
    0 ≤ E ∧ E ≤ (2*m+1)*∑ i, |y i-z i| := by
  dsimp only
  have he : (∑ i, (y i-x i)^2) -
      ((2*k+1)*(∑ i, (y i-x i)) - (Fintype.card ι : ℤ)*k*(k+1)) =
      ∑ i, (y i-x i-k)*(y i-x i-k-1) := by
    have hp (i : ι) : (y i-x i-k)*(y i-x i-k-1) =
        (y i-x i)^2 - (2*k+1)*(y i-x i) + k*(k+1) := by ring
    simp_rw [hp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [he, Finset.mul_sum]
  have h (i : ι) := pair_band_point m k (x i) (y i) (z i)
    hm hk hk' (hd i) (hd' i) (hz i) (hz' i)
  exact ⟨Finset.sum_nonneg fun i _ => (h i).1, Finset.sum_le_sum fun i _ => (h i).2⟩
```
