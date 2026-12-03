```lean
namespace PrivateOneSide
open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

theorem row_budget (M B L : Matrix V V ℚ) (d : V) (y : V → ℚ)
    (hMB : M * B = 1) (hB : ∀ i j, 0 ≤ B i j) (hLd : ∀ i, L i d = 0)
    (hyN : ∀ j, j ≠ d → (y ᵥ* (M + L)) j ≤ 0) (k : V) :
    y k + ((y ᵥ* L) ᵥ* B) k ≤ (y ᵥ* M) d * B d k := by
  let a := (y ᵥ* M) d
  have hdom (j : V) : (y ᵥ* (M + L)) j ≤ (Pi.single d a) j := by
    by_cases h : j = d
    · subst j
      have hz : (y ᵥ* L) d = 0 := by
        change (∑ i, y i * L i d) = 0
        simp [hLd]
      rw [vecMul_add]
      simp [hz, a]
    · simpa [Pi.single_apply, h, Ne.symm h] using hyN j h
  have hmul : ((y ᵥ* (M + L)) ᵥ* B) k ≤ ((Pi.single d a) ᵥ* B) k :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hdom j) (hB j k))
  have he : ((Pi.single d a) ᵥ* B) k = a * B d k :=
    single_dotProduct (fun j => B j k) a d
  rw [vecMul_add, add_vecMul, vecMul_vecMul, hMB, vecMul_one, he] at hmul
  exact hmul

theorem private_entry (M B L : Matrix V V ℚ) (d : V) (y : V → ℚ)
    (hMB : M * B = 1) (hB : ∀ i j, 0 ≤ B i j) (hLd : ∀ i, L i d = 0)
    (hL : ∀ i j, 0 ≤ L i j) (hy : ∀ i, 0 ≤ y i)
    (hyN : ∀ j, j ≠ d → (y ᵥ* (M + L)) j ≤ 0) (i j k : V) :
    y k + y i * L i j * B j k ≤ (y ᵥ* M) d * B d k := by
  have hn (t : V) : 0 ≤ (y ᵥ* L) t :=
    Finset.sum_nonneg (fun s _ => mul_nonneg (hy s) (hL s t))
  have hi : y i * L i j ≤ (y ᵥ* L) j :=
    Finset.single_le_sum (fun s _ => mul_nonneg (hy s) (hL s j)) (Finset.mem_univ i)
  have hj : (y ᵥ* L) j * B j k ≤ ((y ᵥ* L) ᵥ* B) k :=
    Finset.single_le_sum (fun t _ => mul_nonneg (hn t) (hB t k)) (Finset.mem_univ j)
  exact (add_le_add_right ((mul_le_mul_of_nonneg_right hi (hB j k)).trans hj) _).trans
    (row_budget M B L d y hMB hB hLd hyN k)

theorem one_LP_exclusion (M B L : Matrix V V ℚ) (d : V) (y : V → ℚ)
    (hMB : M * B = 1) (hB : ∀ i j, 0 ≤ B i j) (hLd : ∀ i, L i d = 0)
    (hL : ∀ i j, 0 ≤ L i j) (hy : ∀ i, 0 ≤ y i)
    (hyN : ∀ j, j ≠ d → (y ᵥ* (M + L)) j ≤ 0) (i j : V)
    (hi : 0 < y i) (hp : 0 < L i j) (harc : 0 < B j d) : 0 < B d d := by
  by_contra! hz
  have hzero := le_antisymm hz (hB d d)
  have h := private_entry M B L d y hMB hB hLd hL hy hyN i j d
  rw [hzero, mul_zero] at h
  linarith [hy d, mul_pos (mul_pos hi hp) harc]

end PrivateOneSide
```
