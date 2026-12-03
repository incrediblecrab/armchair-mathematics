```lean
theorem li_toeplitz_of_cosine_sums {ι : Type*} (θ : ι → ℝ) (L : ℤ → ℝ)
    (hL : ∀ n : ℤ, HasSum (fun a => 1 - Real.cos ((n : ℝ) * θ a)) (L n))
    (N : ℕ) (v : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * v j *
      (L ((i : ℤ) - (j : ℤ) + 1) - 2 * L ((i : ℤ) - (j : ℤ)) +
       L ((i : ℤ) - (j : ℤ) - 1)) := by
  classical
  let c (a : ι) (i : ℕ) := Real.cos ((i : ℝ) * θ a)
  let d (a : ι) (i : ℕ) := Real.sin ((i : ℝ) * θ a)
  let k (a : ι) := 2 * (1 - Real.cos (θ a))
  have hb (i j : ℕ) : HasSum
      (fun a => k a * (c a i * c a j + d a i * d a j))
      (L ((i : ℤ) - (j : ℤ) + 1) - 2 * L ((i : ℤ) - (j : ℤ)) +
       L ((i : ℤ) - (j : ℤ) - 1)) := by
    let n : ℤ := (i : ℤ) - (j : ℤ)
    have he (a : ι) :
        1 - Real.cos (((n + 1 : ℤ) : ℝ) * θ a) -
        2 * (1 - Real.cos ((n : ℝ) * θ a)) +
        (1 - Real.cos (((n - 1 : ℤ) : ℝ) * θ a)) =
        k a * (c a i * c a j + d a i * d a j) := by
      dsimp only [n, k, c, d]
      push_cast
      simp only [add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub, Real.sin_sub]
      ring
    simpa only [Pi.add_apply, Pi.sub_apply, he] using
      (((hL (n + 1)).sub ((hL n).mul_left 2)).add (hL (n - 1)))
  have exch (S : Finset ℕ) (f : ℕ → ι → ℝ) (g : ℕ → ℝ)
      (hf : ∀ i, HasSum (f i) (g i)) :
      HasSum (fun a => ∑ i ∈ S, f i a) (∑ i ∈ S, g i) := by
    induction S using Finset.induction_on with
    | empty => simpa using (hasSum_zero : HasSum (fun _ : ι => (0 : ℝ)) 0)
    | @insert i S hi ih => simpa only [Finset.sum_insert hi] using (hf i).add ih
  have ht : HasSum
      (fun a => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        v i * v j * (k a * (c a i * c a j + d a i * d a j)))
      (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, v i * v j *
        (L ((i : ℤ) - (j : ℤ) + 1) - 2 * L ((i : ℤ) - (j : ℤ)) +
         L ((i : ℤ) - (j : ℤ) - 1))) := by
    apply exch
    intro i
    apply exch
    intro j
    exact (hb i j).mul_left (v i * v j)
  rw [← ht.tsum_eq]
  apply tsum_nonneg
  intro a
  calc
    0 ≤ k a * ((∑ i ∈ Finset.range N, v i * c a i) ^ 2 +
        (∑ i ∈ Finset.range N, v i * d a i) ^ 2) :=
      mul_nonneg (by dsimp [k]; linarith [Real.cos_le_one (θ a)])
        (add_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
```
