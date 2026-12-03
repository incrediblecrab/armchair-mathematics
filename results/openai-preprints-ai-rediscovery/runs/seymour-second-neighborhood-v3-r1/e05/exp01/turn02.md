```lean
namespace PrivateDeletion
open Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

theorem pairing (M B : Matrix V V ℚ) (hMB : M * B = 1) (hBM : B * M = 1)
    (d : V) (x y : V → ℚ) (hx : x d = 0) (hy : y d = 0) (a b : ℚ) :
    (Pi.single d a - y ᵥ* M) ⬝ᵥ (B *ᵥ (Pi.single d b - M *ᵥ x)) =
      a * b * B d d + y ⬝ᵥ (M *ᵥ x) := by
  have he : (B *ᵥ Pi.single d b) d = B d d * b := dotProduct_single (B d) b d
  rw [mulVec_sub, mulVec_mulVec, hBM, one_mulVec, sub_dotProduct,
    dotProduct_sub, dotProduct_sub, single_dotProduct, he, single_dotProduct,
    dotProduct_mulVec (y ᵥ* M) B _, vecMul_vecMul, hMB, vecMul_one,
    dotProduct_single, hx, hy, dotProduct_mulVec y M x]
  ring

theorem col_nonneg (A : Matrix V V ℚ) (hA : ∀ i j, 0 ≤ A i j)
    (v : V → ℚ) (hv : ∀ j, 0 ≤ v j) (i : V) : 0 ≤ (A *ᵥ v) i :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (hA i j) (hv j))

theorem row_nonneg (A : Matrix V V ℚ) (hA : ∀ i j, 0 ≤ A i j)
    (v : V → ℚ) (hv : ∀ j, 0 ≤ v j) (i : V) : 0 ≤ (v ᵥ* A) i :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (hv j) (hA j i))

theorem private_bound (M B L : Matrix V V ℚ)
    (hMB : M * B = 1) (hBM : B * M = 1)
    (hB : ∀ i j, 0 ≤ B i j) (hL : ∀ i j, 0 ≤ L i j)
    (d : V) (x y : V → ℚ) (hxd : x d = 0) (hyd : y d = 0)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hNx : ∀ i, i ≠ d → ((M + L) *ᵥ x) i ≤ 0)
    (hyN : ∀ j, j ≠ d → (y ᵥ* (M + L)) j ≤ 0) :
    y ⬝ᵥ (L *ᵥ x) ≤ (y ᵥ* M) d * (M *ᵥ x) d * B d d := by
  let a := (y ᵥ* M) d
  let b := (M *ᵥ x) d
  let p := Pi.single d a - y ᵥ* M
  let q := Pi.single d b - M *ᵥ x
  have hp (i : V) : 0 ≤ p i := by
    by_cases h : i = d
    · subst i; simp [p, a]
    · have hn := hyN i h
      rw [vecMul_add] at hn
      change (y ᵥ* M) i + (y ᵥ* L) i ≤ 0 at hn
      have hm : (y ᵥ* M) i ≤ 0 := by linarith [row_nonneg L hL y hy i]
      simpa [p, Pi.single_apply, h, Ne.symm h] using hm
  have hq (i : V) : 0 ≤ q i := by
    by_cases h : i = d
    · subst i; simp [q, b]
    · have hn := hNx i h
      rw [add_mulVec] at hn
      change (M *ᵥ x) i + (L *ᵥ x) i ≤ 0 at hn
      have hm : (M *ᵥ x) i ≤ 0 := by linarith [col_nonneg L hL x hx i]
      simpa [q, Pi.single_apply, h, Ne.symm h] using hm
  have hprod : 0 ≤ p ⬝ᵥ (B *ᵥ q) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (col_nonneg B hB q hq i))
  have hid : p ⬝ᵥ (B *ᵥ q) = a * b * B d d + y ⬝ᵥ (M *ᵥ x) :=
    pairing M B hMB hBM d x y hxd hyd a b
  have hdual : y ⬝ᵥ ((M + L) *ᵥ x) ≤ 0 := by
    change (∑ i, y i * ((M + L) *ᵥ x) i) ≤ 0
    apply Finset.sum_nonpos
    intro i _
    by_cases h : i = d
    · simp [h, hyd]
    · exact mul_nonpos_of_nonneg_of_nonpos (hy i) (hNx i h)
  rw [add_mulVec, dotProduct_add] at hdual
  change _ ≤ a * b * B d d
  linarith

end PrivateDeletion
```
