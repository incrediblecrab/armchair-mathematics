```lean
-- One half of a unimodal smoothing kernel. The q's are probabilities
-- of consecutive disjoint threshold windows for the coarse tree blocks.
theorem dyTreeLinearFlux (p q : ℕ → ℝ) (A B : ℝ)
    (hp : Antitone p) (hp0 : ∀ i, 0 ≤ p i)
    (hq : ∀ r : ℕ, ∑ i ∈ Finset.range r, q i ≤ A + B * (r : ℝ))
    (m : ℕ) :
    ∑ i ∈ Finset.range m, p i * q i ≤
      p 0 * A + B * ∑ i ∈ Finset.range m, p i := by
  have aux (n : ℕ) :
      (∑ i ∈ Finset.range n, p i * q i) +
        p n * (A + B * (n : ℝ) - ∑ i ∈ Finset.range n, q i) ≤
      p 0 * A + B * ∑ i ∈ Finset.range n, p i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step := mul_le_mul_of_nonneg_right (hp (Nat.le_succ n))
        (sub_nonneg.mpr (hq (n+1)))
      simp only [Finset.sum_range_succ, Nat.cast_succ] at step ⊢
      linarith only [ih, step]
  have rem := mul_nonneg (hp0 m) (sub_nonneg.mpr (hq m))
  linarith only [aux m, rem]

theorem dyTreeWindowPrefix (q : ℕ → ℝ) (K : ℕ) (hK : 0 < K)
    (A : ℝ) (hA : 0 ≤ A) (hq0 : ∀ i, 0 ≤ q i)
    (hcap : ∀ s, ∑ j ∈ Finset.range K, q (s+j) ≤ A) (r : ℕ) :
    ∑ i ∈ Finset.range r, q i ≤ A + (A / (K : ℝ)) * (r : ℝ) := by
  have blocks (b : ℕ) :
      ∑ i ∈ Finset.range (b*K), q i ≤ (b : ℝ)*A := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Nat.cast_succ]
      linarith only [ih, hcap (b*K)]
  have hr : r ≤ (r/K+1)*K := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm (r/K) K]
    have hm := Nat.mod_add_div r K
    have hl := Nat.mod_lt r hK
    omega
  have hdiv : ((r/K : ℕ) : ℝ)*(K : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self r K
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have he := mul_le_mul_of_nonneg_right ((le_div_iff₀ hKR).mpr hdiv) hA
  calc
    _ ≤ ∑ i ∈ Finset.range ((r/K+1)*K), q i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) (fun i _ _ => hq0 i)
    _ ≤ _ := blocks (r/K+1)
    _ ≤ A + (A / (K : ℝ)) * (r : ℝ) := by
      push_cast
      linarith only [he]

-- If every K neighboring fine windows carry total coarse probability
-- at most A, convolution costs A/K plus the two binomial mode terms.
theorem dyTreeTwoScaleSmoothing (p q : Bool → ℕ → ℝ) (m : Bool → ℕ)
    (K : ℕ) (hK : 0 < K) (A M : ℝ) (hA : 0 ≤ A)
    (hp : ∀ s, Antitone (p s)) (hp0 : ∀ s i, 0 ≤ p s i)
    (hq0 : ∀ s i, 0 ≤ q s i)
    (hmode : ∀ s, p s 0 ≤ M)
    (hmass : (∑ s : Bool, ∑ i ∈ Finset.range (m s), p s i) ≤ 1)
    (hcap : ∀ s u, ∑ j ∈ Finset.range K, q s (u+j) ≤ A) :
    (∑ s : Bool, ∑ i ∈ Finset.range (m s), p s i * q s i) ≤
      A * (2*M + 1/(K : ℝ)) := by
  have half (s : Bool) :
      (∑ i ∈ Finset.range (m s), p s i * q s i) ≤
        M*A + (A/(K : ℝ)) * ∑ i ∈ Finset.range (m s), p s i := by
    apply (dyTreeLinearFlux (p s) (q s) A (A/(K : ℝ)) (hp s) (hp0 s)
      (dyTreeWindowPrefix (q s) K hK A hA (hq0 s) (hcap s)) (m s)).trans
    exact add_le_add_right (mul_le_mul_of_nonneg_right (hmode s) hA) _
  rw [Fintype.sum_bool] at hmass ⊢
  have h := mul_le_mul_of_nonneg_left hmass (show 0 ≤ A/(K : ℝ) by positivity)
  linarith only [half true, half false, h]
```
