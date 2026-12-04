```lean
noncomputable def dnJacobiAtOneCoeff (β : ℝ) (m l : ℕ) : ℝ :=
  (-1 : ℝ)^l * (m.choose l : ℝ) *
    (∏ j ∈ Finset.range l, (β + (m : ℝ) + 1 + (j : ℝ))) / (l.factorial : ℝ)

noncomputable def dnNewtonJacobiRow (β : ℝ) (m : ℕ) (c : ℕ → ℂ) : ℂ :=
  ∑ l ∈ Finset.range (m + 1),
    ((dnJacobiAtOneCoeff β m l : ℂ) / ((l : ℂ) + 1)) *
      ∑ k ∈ Finset.range (l + 1), c k

noncomputable def dnJacobiPrimitive (β : ℝ) (m : ℕ) (t : ℂ) : ℂ :=
  ∑ l ∈ Finset.range (m + 1),
    ((dnJacobiAtOneCoeff β m l : ℂ) / ((l : ℂ) + 1)) * (1 - (1 - t)^(l + 1))

theorem dnNewtonJacobiRow_hasSum {ι : Type*} (a t : ι → ℂ) (c : ℕ → ℂ)
    (hc : ∀ k : ℕ, HasSum (fun n => a n * (t n * (1 - t n)^k)) (c k))
    (β : ℝ) (m : ℕ) :
    HasSum (fun n => a n * dnJacobiPrimitive β m (t n)) (dnNewtonJacobiRow β m c) := by
  have geom (u : ℂ) (K : ℕ) :
      ∑ k ∈ Finset.range K, u * (1 - u)^k = 1 - (1 - u)^K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have H (l : ℕ) : HasSum (fun n => a n * (1 - (1 - t n)^(l + 1)))
      (∑ k ∈ Finset.range (l + 1), c k) := by
    have H' : HasSum (fun n => ∑ k ∈ Finset.range (l + 1), a n * (t n * (1 - t n)^k))
        (∑ k ∈ Finset.range (l + 1), c k) := hasSum_sum (fun k _ => hc k)
    simpa only [← Finset.mul_sum, geom] using H'
  let d (l : ℕ) : ℂ := (dnJacobiAtOneCoeff β m l : ℂ) / ((l : ℂ) + 1)
  have S : HasSum (fun n => ∑ l ∈ Finset.range (m + 1), d l * (a n * (1 - (1 - t n)^(l+1))))
      (dnNewtonJacobiRow β m c) := hasSum_sum (fun l _ => (H l).mul_left (d l))
  convert S using 1
  funext n
  rw [dnJacobiPrimitive, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun l _ => mul_left_comm _ _ _)

theorem dnNewtonJacobiRow_initial (c : ℕ → ℂ) :
    dnNewtonJacobiRow (1/4) 0 c = c 0 ∧
    dnNewtonJacobiRow (1/4) 1 c = -(c 0 + 9 * c 1) / 8 ∧
    dnNewtonJacobiRow (1/4) 2 c = (5 * c 0 - 91 * c 1 + 221 * c 2) / 96 := by
  norm_num [dnNewtonJacobiRow, dnJacobiAtOneCoeff, Finset.sum_range_succ,
    Finset.prod_range_succ, Nat.choose, Nat.factorial] <;>
    constructor <;> ring
```
