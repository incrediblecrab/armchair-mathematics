```lean
open scoped BigOperators

-- Local inverse for imposing coprimality at a prime:
-- (1-X)(1-Y)/(1-X-Y) = 1 + XY/(1-X-Y).
def bdLiftCoeff : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | i + 1, j + 1 => (i+j).choose i

theorem bd_lift_local_recurrence (i j : ℕ) :
    bdLiftCoeff (i+1) (j+1) =
      bdLiftCoeff i (j+1) + bdLiftCoeff (i+1) j +
        (if i = 0 ∧ j = 0 then 1 else 0) := by
  cases i <;> cases j <;>
    simp [bdLiftCoeff, Nat.succ_add, Nat.add_succ, Nat.choose_succ_succ]

theorem bd_lift_generating_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x+y < 1) :
    HasSum (fun k : ℕ => ∑ i ∈ Finset.range (k+1),
      (k.choose i : ℝ) * x^(i+1) * y^(k-i+1))
      ((1-x)*(1-y)/(1-x-y)-1) := by
  have hc (k : ℕ) : (∑ i ∈ Finset.range (k+1),
      (k.choose i : ℝ) * x^(i+1) * y^(k-i+1)) = (x*y)*(x+y)^k := by
    rw [add_pow x y k, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [pow_succ]
    ring
  have hd : 1-(x+y) ≠ 0 := (sub_pos.mpr hxy).ne'
  have he : (1-x)*(1-y)/(1-x-y)-1 = (x*y)*(1-(x+y))⁻¹ := by
    rw [show 1-x-y = 1-(x+y) by ring]
    field_simp [hd] <;> ring
  simp_rw [hc]
  rw [he]
  exact ((hasSum_geometric_of_lt_one (add_nonneg hx hy) hxy).mul_left (x*y))

-- A product bound independent of the number of primes. At the intended
-- weights x_p = y_p = p^(-1/2-ε), leave 2 and 3 out of the coprimality sieve.
theorem bd_lift_product_budget {ι : Type*} (S : Finset ι) (x y : ι → ℝ)
    {r : ℝ} (hr : r < 1) (hx : ∀ p ∈ S, 0 ≤ x p) (hy : ∀ p ∈ S, 0 ≤ y p)
    (hxy : ∀ p ∈ S, x p + y p ≤ r) :
    (∏ p ∈ S, ((1-x p)*(1-y p)/(1-x p-y p))) ≤
      Real.exp (∑ p ∈ S, x p*y p/(1-r)) := by
  have hden (p : ι) (hp : p ∈ S) : 0 < 1-x p-y p := by
    linarith only [hxy p hp, hr]
  have hid (p : ι) (hp : p ∈ S) :
      (1-x p)*(1-y p)/(1-x p-y p) = 1 + x p*y p/(1-x p-y p) := by
    field_simp [(hden p hp).ne'] <;> ring
  calc
    _ ≤ ∏ p ∈ S, Real.exp (x p*y p/(1-r)) := by
      apply Finset.prod_le_prod
      · intro p hp
        rw [hid p hp]
        exact add_nonneg zero_le_one
          (div_nonneg (mul_nonneg (hx p hp) (hy p hp)) (hden p hp).le)
      · intro p hp
        rw [hid p hp]
        have hb := div_le_div_of_nonneg_left (mul_nonneg (hx p hp) (hy p hp))
          (sub_pos.mpr hr) (show 1-r ≤ 1-x p-y p by linarith only [hxy p hp])
        linarith only [hb, Real.add_one_le_exp (x p*y p/(1-r))]
    _ = _ := by rw [Real.exp_sum]
```
