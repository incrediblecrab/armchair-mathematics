```lean
def psEdge : Fin 10 → Fin 5 × Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def psHit (j : Fin 10) (v : Fin 16) : ℕ :=
  if v.val.testBit (psEdge j).1.val = v.val.testBit (psEdge j).2.val then 0 else 1

def psReward : Fin 16 → ℕ :=
  ![0,8,8,8,10,12,12,10,10,12,12,10,10,12,12,10]

def psPrice (j : Fin 10) : ℕ := if j.val < 7 then 2 else 3

theorem psPackingDual {ι κ : Type*} [Fintype ι] [Fintype κ]
    (m reward : ι → ℕ) (price : κ → ℕ) (hit : κ → ι → ℕ) (D : ℕ)
    (hcol : ∀ i, reward i ≤ ∑ j, price j * hit j i)
    (hcap : ∀ j, (∑ i, hit j i * m i) ≤ D) :
    (∑ i, reward i * m i) ≤ (∑ j, price j) * D := by
  calc
    _ ≤ ∑ i, (∑ j, price j * hit j i) * m i :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hcol i)
    _ = ∑ j, price j * ∑ i, hit j i * m i := by
      simp only [Finset.sum_mul, Finset.mul_sum, Nat.mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ j, price j * D :=
      Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hcap j)
    _ = _ := by rw [Finset.sum_mul]

theorem psFiveBounds (m : Fin 16 → ℕ) (D : ℕ)
    (hcap : ∀ j, (∑ v, psHit j v * m v) ≤ D) :
    (∑ v, psReward v * m v) ≤ 23 * D ∧
    (∑ v, psReward v * m v) ≤ 12 * ∑ v, m v := by
  constructor
  · have hc : ∀ v, psReward v ≤ ∑ j, psPrice j * psHit j v := by decide
    have hp : (∑ j, psPrice j) = 23 := by decide
    simpa only [hp] using psPackingDual m psReward psPrice psHit D hc hcap
  · have hr : ∀ v, psReward v ≤ 12 := by decide
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_right _ (hr v)

theorem psFiveHighDegree (m : Fin 16 → ℕ) (D : ℕ) (hD : 3 ≤ D)
    (hcap : ∀ j, (∑ v, psHit j v * m v) ≤ D) :
    5 * (∑ v, psReward v * m v)^2 ≤ 529 * D^2 * ∑ v, m v := by
  obtain ⟨h₁,h₂⟩ := psFiveBounds m D hcap
  have hh := Nat.mul_le_mul h₁ h₂
  have hd : 1380 ≤ 529 * D := by omega
  have he := Nat.mul_le_mul_right (D * ∑ v, m v) hd
  nlinarith only [hh, he]
```
