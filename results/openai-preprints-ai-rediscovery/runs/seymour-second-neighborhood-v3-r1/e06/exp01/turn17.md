```lean
namespace CrossDeletionBudget

open Matrix
open _root_.Problem.Problem.PrivateDeletion (row_nonneg col_nonneg)

variable {V : Type} [Fintype V] [DecidableEq V]

-- y is a forward dual after deleting d; z is a reverse dual after
-- deleting v. L and K record the respective lost exact seconds,
-- padded by zero on the deleted row and column. The bound retains
-- the interaction of both loss matrices through the same inverse.
theorem mixed_private_bound (M B L K : Matrix V V ℚ)
    (hMB : M * B = 1) (hBM : B * M = 1)
    (hB : ∀ i j, 0 ≤ B i j)
    (hL : ∀ i j, 0 ≤ L i j) (hK : ∀ i j, 0 ≤ K i j)
    (d v : V) (a b : ℚ) (y z : V → ℚ)
    (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (left : ∀ j, (y ᵥ* (M + L)) j ≤ (Pi.single d a) j)
    (right : ∀ i, ((M + K) *ᵥ z) i ≤ (Pi.single v b) i) :
    max (b * y v + (y ᵥ* L) ⬝ᵥ z) (a * z d + y ⬝ᵥ (K *ᵥ z)) +
      (y ᵥ* L) ⬝ᵥ (B *ᵥ (K *ᵥ z)) ≤ a * b * B d v := by
  let p := Pi.single d a - y ᵥ* M
  let q := Pi.single v b - M *ᵥ z
  have hp (j : V) : (y ᵥ* L) j ≤ p j := by
    have H := left j
    rw [vecMul_add] at H
    change (y ᵥ* M) j + (y ᵥ* L) j ≤ _ at H
    change _ ≤ (Pi.single d a) j - (y ᵥ* M) j
    linarith
  have hq (i : V) : (K *ᵥ z) i ≤ q i := by
    have H := right i
    rw [add_mulVec] at H
    change (M *ᵥ z) i + (K *ᵥ z) i ≤ _ at H
    change _ ≤ (Pi.single v b) i - (M *ᵥ z) i
    linarith
  have hL0 := row_nonneg L hL y hy
  have hK0 := col_nonneg K hK z hz
  have hBK0 := col_nonneg B hB (K *ᵥ z) hK0
  have hBq (i : V) : (B *ᵥ (K *ᵥ z)) i ≤ (B *ᵥ q) i :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hq j) (hB i j)
  have cross : (y ᵥ* L) ⬝ᵥ (B *ᵥ (K *ᵥ z)) ≤ p ⬝ᵥ (B *ᵥ q) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul (hp i) (hBq i) (hBK0 i) ((hL0 i).trans (hp i))
  have pz : (y ᵥ* L) ⬝ᵥ z ≤ p ⬝ᵥ z :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hp i) (hz i)
  have yq : y ⬝ᵥ (K *ᵥ z) ≤ y ⬝ᵥ q :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq i) (hy i)
  have single : (B *ᵥ Pi.single v b) d = B d v * b := dotProduct_single (B d) b v
  have eqd : (B *ᵥ q) d = B d v * b - z d := by
    dsimp only [q]
    rw [mulVec_sub, mulVec_mulVec, hBM, one_mulVec]
    exact congrArg (fun s => s - z d) single
  have e₁ : p ⬝ᵥ (B *ᵥ q) = a * b * B d v - b * y v - p ⬝ᵥ z := by
    dsimp only [q]
    rw [mulVec_sub, mulVec_mulVec, hBM, one_mulVec, dotProduct_sub]
    have H : p ⬝ᵥ (B *ᵥ Pi.single v b) = a * b * B d v - b * y v := by
      dsimp only [p]
      rw [sub_dotProduct, single_dotProduct, single,
        dotProduct_mulVec (y ᵥ* M) B _, vecMul_vecMul, hMB, vecMul_one,
        dotProduct_single]
      ring
    rw [H]
  have e₂ : p ⬝ᵥ (B *ᵥ q) = a * b * B d v - a * z d - y ⬝ᵥ q := by
    dsimp only [p]
    rw [sub_dotProduct, single_dotProduct, eqd, dotProduct_mulVec (y ᵥ* M) B _,
      vecMul_vecMul, hMB, vecMul_one]
    ring
  apply le_sub_iff_add_le.mp
  apply max_le
  · linarith only [e₁, cross, pz]
  · linarith only [e₂, cross, yq]

end CrossDeletionBudget
```
