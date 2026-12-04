```lean
namespace BatchDeletion

open scoped BigOperators

noncomputable def potential (d : ℝ) : ℝ :=
  Real.log (Real.exp 2 + d) / (Real.exp 2 + d)

noncomputable def price (d : ℝ) : ℝ :=
  (Real.log (Real.exp 2 + d) - 1) / (Real.exp 2 + d)^2

noncomputable def vertexCost (d : ℝ) : ℝ :=
  (Real.exp 2 * Real.log (Real.exp 2 + d) + d) / (Real.exp 2 + d)^2

noncomputable def rebate (d b : ℝ) : ℝ :=
  (Real.log (Real.exp 2 + (d - b)) - 2) * b^2 /
    ((Real.exp 2 + d)^2 * (Real.exp 2 + (d - b)))

private theorem log_step {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    Real.log x / x + (Real.log x - 1) / x^2 * (x - y) +
      (Real.log y - 2) * (x - y)^2 / (x^2 * y) ≤ Real.log y / y := by
  have hx := hy.trans_le hyx
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have h' : (Real.log x - Real.log y + 1) * y ≤ x :=
    (le_div_iff₀ hy).mp (by linarith)
  apply sub_nonneg.mp
  have he :
      Real.log y / y - (Real.log x / x + (Real.log x - 1) / x^2 * (x - y) +
        (Real.log y - 2) * (x - y)^2 / (x^2 * y)) =
      (2*x - y) * ((x-y) - y * (Real.log x - Real.log y)) / (x^2 * y) := by
    field_simp [hx.ne', hy.ne'] <;> ring
  rw [he]
  exact div_nonneg (mul_nonneg (by linarith) (by nlinarith only [h'])) (by positivity)

private theorem swap_ends {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → V → ℝ) :
    (∑ v, ∑ u ∈ G.neighborFinset v, f v u) =
      ∑ v, ∑ u ∈ G.neighborFinset v, f u v := by
  classical
  have hn (v : V) :
      G.neighborFinset v = Finset.univ.filter (fun u => G.Adj v u) := by
    ext u
    simp
  simp_rw [hn, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : G.Adj v u
  · simp [h, G.symm h]
  · have h' : ¬ G.Adj u v := fun e => h (G.symm e)
    simp [h, h']

/-- Take `z` to be the indicator of the closed neighborhood of an independent
batch. The first difference is then the actual loss of the vertexwise
logarithmic potential upon taking that batch. For a regular graph the
oriented-edge correction vanishes and the last term on the right charges
only edges internal to the deleted set, twice each. In an irregular graph
the correction is linear in `z`, so for a randomized batch it depends only
on the one-vertex coverage probabilities, not on joint coverage. -/
theorem logarithmic_batch_deletion {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (z : V → ℝ) (hz₀ : ∀ v, 0 ≤ z v) (hz₁ : ∀ v, z v ≤ 1) :
    let d := fun v : V => ((G.neighborFinset v).card : ℝ)
    let b := fun v : V => ∑ u ∈ G.neighborFinset v, z u
    let s := fun v : V => price (d v)
    (∑ v, potential (d v) - (1 - z v) * potential (d v - b v) +
      (1 - z v) * rebate (d v) (b v)) +
      (∑ v, ∑ u ∈ G.neighborFinset v, (s v - s u) * (z u - z v)) / 2 ≤
      ∑ v, z v * (vertexCost (d v) + s v * b v) := by
  classical
  let d := fun v : V => ((G.neighborFinset v).card : ℝ)
  let b := fun v : V => ∑ u ∈ G.neighborFinset v, z u
  let s := fun v : V => price (d v)
  change (∑ v, potential (d v) - (1 - z v) * potential (d v - b v) +
      (1 - z v) * rebate (d v) (b v)) +
      (∑ v, ∑ u ∈ G.neighborFinset v, (s v - s u) * (z u - z v)) / 2 ≤
      ∑ v, z v * (vertexCost (d v) + s v * b v)
  have hd (v : V) : 0 ≤ d v := by dsimp [d]; positivity
  have hb₀ (v : V) : 0 ≤ b v := Finset.sum_nonneg (fun u _ => hz₀ u)
  have hb₁ (v : V) : b v ≤ d v := by
    calc
      b v ≤ ∑ _u ∈ G.neighborFinset v, (1 : ℝ) :=
        Finset.sum_le_sum fun u _ => hz₁ u
      _ = d v := by simp [d]
  have ht (v : V) :
      potential (d v) + s v * b v + rebate (d v) (b v) ≤
        potential (d v - b v) := by
    have hy : 0 < Real.exp 2 + (d v - b v) :=
      add_pos_of_pos_of_nonneg (Real.exp_pos _) (sub_nonneg.mpr (hb₁ v))
    have hxy : Real.exp 2 + (d v - b v) ≤ Real.exp 2 + d v := by
      linarith [hb₀ v]
    have he : Real.exp 2 + d v - (Real.exp 2 + (d v - b v)) = b v := by ring
    simpa only [potential, s, price, rebate, he] using log_step hy hxy
  have hcost (v : V) : potential (d v) - s v * d v = vertexCost (d v) := by
    have hx : 0 < Real.exp 2 + d v := add_pos_of_pos_of_nonneg (Real.exp_pos _) (hd v)
    dsimp only [potential, s, price, vertexCost]
    field_simp [hx.ne'] <;> ring
  let m := fun v u : V => s v * (z u - z v)
  have hm (v u : V) : (s v - s u) * (z u - z v) = m v u + m u v := by
    dsimp [m]
    ring
  have hrow (v : V) :
      (∑ u ∈ G.neighborFinset v, m v u) = s v * (b v - d v * z v) := by
    dsimp only [m, b, d]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hc :
      (∑ v, ∑ u ∈ G.neighborFinset v, (s v - s u) * (z u - z v)) / 2 =
        ∑ v, s v * (b v - d v * z v) := by
    calc
      _ = ((∑ v, ∑ u ∈ G.neighborFinset v, m v u) +
          (∑ v, ∑ u ∈ G.neighborFinset v, m u v)) / 2 := by
            simp_rw [hm, Finset.sum_add_distrib]
      _ = _ := by
        rw [← swap_ends G m]
        simp_rw [hrow]
        ring
  rw [hc, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  rw [← hcost v]
  have h := mul_le_mul_of_nonneg_left (ht v) (sub_nonneg.mpr (hz₁ v))
  nlinarith only [h]

end BatchDeletion
```
