```lean
namespace AffinePartition

theorem metric_vertex_reduction {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a x : ι → ℝ) (q : ι → κ → ℝ) (h : κ → ℝ) (T : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hx : ∀ i, 0 < x i)
    (hh : ∀ j, h j ∈ Set.Icc (0 : ℝ) 1)
    (hsq : ∀ i, x i ^ 2 = ∑ j, q i j * h j)
    (vertices : ∀ v : κ → ℝ, (∀ j, v j = 0 ∨ v j = 1) →
      T ≤ ∑ i, a i * (3 - ∑ j, q i j * v j) / 2) :
    T ≤ ∑ i, a i / x i := by
  classical
  let c : κ → ℝ := fun j => ∑ i, a i * q i j
  let v : κ → ℝ := fun j => if 0 ≤ c j then 1 else 0
  have hv (j : κ) : v j = 0 ∨ v j = 1 := by
    by_cases hj : 0 ≤ c j <;> simp [v, hj]
  have hmax : (∑ j, c j * h j) ≤ ∑ j, c j * v j := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : 0 ≤ c j
    · simpa only [v, if_pos hj] using mul_le_mul_of_nonneg_left (hh j).2 hj
    · simpa only [v, if_neg hj, mul_zero] using
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hj) (hh j).1
  have rewrite_cost (u : κ → ℝ) :
      (∑ i, a i * (3 - ∑ j, q i j * u j) / 2) =
        ((∑ i, a i * 3) - ∑ j, c j * u j) / 2 := by
    simp only [← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
      ← mul_assoc, c, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun i j => a i * q i j * u j)]
  calc
    T ≤ ∑ i, a i * (3 - ∑ j, q i j * v j) / 2 := vertices v hv
    _ ≤ ∑ i, a i * (3 - ∑ j, q i j * h j) / 2 := by
      rw [rewrite_cost, rewrite_cost]
      linarith
    _ ≤ ∑ i, a i / x i := by
      apply Finset.sum_le_sum
      intro i _
      rw [← hsq i, le_div_iff₀ (hx i)]
      have hp := mul_nonneg (sq_nonneg (x i - 1)) (show 0 ≤ x i + 2 by linarith [hx i])
      nlinarith only [mul_nonneg (ha i) hp]

theorem lattice22_integer_cut (N e m f : ℕ)
    (H :
      (N = 19 ∧ 3299988 ≤ 30002*e + 21001*m + 12001*f) ∨
      (N = 20 ∧ 3608328 ≤ 30003*e + 19414*m + 12354*f ∧
        1209523908 ≤ 10000002*e + 7073172*m + 3902440*f) ∨
      (N = 21 ∧ 396036 ≤ 3002*e + 2101*m + 1201*f)) :
    10 * ((N+2)^2 / 4) ≤ 10*e + 7*m + 4*f := by
  rcases H with ⟨rfl,h⟩ | ⟨rfl,h₁,h₂⟩ | ⟨rfl,h⟩
  · norm_num
    omega
  · norm_num
    by_contra! h
    have hm : m ≤ 13 := by omega
    have hf : f ≤ 5 := by omega
    interval_cases m <;> interval_cases f <;> omega
  · norm_num
    omega

end AffinePartition
```
