```lean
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
      rw [add_mul, one_mul]
      calc
        _ ≤ (r : ℝ)/(K : ℝ)*A + A := add_le_add he le_rfl
        _ = _ := by ring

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
    exact add_le_add (mul_le_mul_of_nonneg_right (hmode s) hA) le_rfl
  rw [Fintype.sum_bool] at hmass ⊢
  have h := mul_le_mul_of_nonneg_left hmass (show 0 ≤ A/(K : ℝ) by positivity)
  calc
    _ ≤ _ := add_le_add (half true) (half false)
    _ = 2*(M*A) + (A/(K : ℝ)) *
          ((∑ i ∈ Finset.range (m true), p true i) +
           (∑ i ∈ Finset.range (m false), p false i)) := by ring
    _ ≤ 2*(M*A) + (A/(K : ℝ))*1 := add_le_add le_rfl h
    _ = _ := by ring

-- Apply with Y = (Q(x) - Q(πx))² for a random permutation within
-- a subtree. Switching from x to πx preserves every ancestor term.
theorem dyTreeManyLarge {α : Type*} [Fintype α] (p Y : α → ℝ) (V C : ℝ)
    (hV : 0 < V) (hC : 0 < C) (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (h2 : 2*V ≤ ∑ i, p i * Y i) (h4 : ∑ i, p i * (Y i)^2 ≤ C*V^2) :
    1 ≤ C * ∑ i, if V ≤ Y i then p i else 0 := by
  classical
  let mass := ∑ i, if V ≤ Y i then p i else 0
  have one (i : α) : (2*C*V) * Y i ≤
      2*C*V^2 + (Y i)^2 + (if V ≤ Y i then (C*V)^2 else 0) := by
    by_cases hi : V ≤ Y i
    · rw [if_pos hi]
      nlinarith only [sq_nonneg (Y i - C*V), mul_nonneg hC.le (sq_nonneg V)]
    · rw [if_neg hi]
      have h := mul_le_mul_of_nonneg_left (show Y i ≤ V by linarith)
        (show 0 ≤ 2*C*V by positivity)
      nlinarith only [h, sq_nonneg (Y i)]
  have hs : (2*C*V)*(∑ i, p i*Y i) ≤
      (2*C*V^2)*(∑ i, p i) + (∑ i, p i*(Y i)^2) + (C*V)^2*mass := by
    simp only [mass, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hi := mul_le_mul_of_nonneg_left (one i) (hp0 i)
    by_cases h : V ≤ Y i <;> simp only [h, if_true, if_false] at hi ⊢ <;>
      linarith only [hi]
  rw [hp] at hs
  have hl := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*C*V by positivity)
  change 1 ≤ C*mass
  apply (mul_le_mul_iff_of_pos_right (show 0 < C*V^2 by positivity)).mp
  nlinarith only [hs, hl, h4]
```
