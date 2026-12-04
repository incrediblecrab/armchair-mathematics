```lean
open scoped BigOperators

noncomputable def bdThinIter (p : ℝ) (x : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => x i
  | k+1, i => (1-p) * bdThinIter p x k i + p * bdThinIter p x k (i+1)

theorem bd_thin_moments (S : Finset ℕ) (a q : ℕ → ℝ) (p : ℝ) (k i : ℕ) :
    bdThinIter p (fun j => ∑ n ∈ S, a n * (q n)^j) k i =
      ∑ n ∈ S, a n * (q n)^i * (1-p+p*q n)^k := by
  induction k generalizing i with
  | zero => simp [bdThinIter]
  | succ k ih =>
    rw [bdThinIter, ih i, ih (i+1), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    rw [pow_succ (q n) i, pow_succ (1-p+p*q n) k]
    ring

theorem bd_thin_scaled_row (S : Finset ℕ) (a t : ℕ → ℝ) (p : ℝ) (k : ℕ) :
    (∑ n ∈ S, a n * (p*t n) * (1-p*t n)^k) =
      p * bdThinIter p (fun j => ∑ n ∈ S, (a n*t n) * (1-t n)^j) k 0 := by
  rw [bd_thin_moments S (fun n => a n*t n) (fun n => 1-t n) p k 0, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  simp only [pow_zero, mul_one, show 1-p+p*(1-t n) = 1-p*t n by ring]
  ring

theorem bd_dilated_mobius_row (S : Finset ℕ) (d k : ℕ) :
    (∑ n ∈ S, ((ArithmeticFunction.moebius (d*n) : ℝ) / ((d:ℝ)*(n:ℝ))^2) *
        (1 - 1/((d:ℝ)*(n:ℝ))^2)^k) =
      (1/(d:ℝ)^2) * bdThinIter (1/(d:ℝ)^2)
        (fun j => ∑ n ∈ S, ((ArithmeticFunction.moebius (d*n) : ℝ) / (n:ℝ)^2) *
          (1 - 1/(n:ℝ)^2)^j) k 0 := by
  have hh (n : ℕ) : 1/(d:ℝ)^2 * (1/(n:ℝ)^2) = 1/((d:ℝ)*(n:ℝ))^2 := by
    rw [div_mul_div_comm, one_mul, mul_pow]
  have he := bd_thin_scaled_row S (fun n => (ArithmeticFunction.moebius (d*n) : ℝ))
    (fun n => 1/(n:ℝ)^2) (1/(d:ℝ)^2) k
  simp_rw [hh] at he
  simpa only [mul_one_div] using he

theorem bd_thin_square_le (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (x : ℕ → ℝ)
    (k i : ℕ) :
    (bdThinIter p x k i)^2 ≤ bdThinIter p (fun j => (x j)^2) k i := by
  induction k generalizing i with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [bdThinIter]
    calc
      _ ≤ (1-p)*(bdThinIter p x k i)^2 + p*(bdThinIter p x k (i+1))^2 := by
        nlinarith only [mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp1))
          (sq_nonneg (bdThinIter p x k i - bdThinIter p x k (i+1)))]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ih i) (sub_nonneg.mpr hp1))
        (mul_le_mul_of_nonneg_left (ih (i+1)) hp)

theorem bd_thin_difference (p : ℝ) (F f : ℕ → ℝ)
    (hF : ∀ i, F (i+1) - F i = f i) (k i : ℕ) :
    bdThinIter p F k (i+1) - bdThinIter p F k i = bdThinIter p f k i := by
  induction k generalizing i with
  | zero => exact hF i
  | succ k ih =>
    simp only [bdThinIter]
    linear_combination (1-p) * ih i + p * ih (i+1)

theorem bd_thin_signed_block (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (x : ℕ → ℝ) (K M : ℕ) :
    (∑ j ∈ Finset.range M, (p * bdThinIter p x (K+j) 0)^2) ≤
      p * (bdThinIter p (fun i => ∑ j ∈ Finset.range i, (x j)^2) (K+M) 0 -
           bdThinIter p (fun i => ∑ j ∈ Finset.range i, (x j)^2) K 0) := by
  let F (i : ℕ) := ∑ j ∈ Finset.range i, (x j)^2
  have hF (i : ℕ) : F (i+1) - F i = (x i)^2 := by
    simp [F, Finset.sum_range_succ]
  have step (k : ℕ) : (p * bdThinIter p x k 0)^2 ≤
      p * (bdThinIter p F (k+1) 0 - bdThinIter p F k 0) := by
    have hd := bd_thin_difference p F (fun j => (x j)^2) hF k 0
    have he : bdThinIter p F (k+1) 0 - bdThinIter p F k 0 =
        p * bdThinIter p (fun j => (x j)^2) k 0 := by
      rw [bdThinIter]
      linear_combination p * hd
    calc
      _ = p^2 * (bdThinIter p x k 0)^2 := mul_pow _ _ _
      _ ≤ p^2 * bdThinIter p (fun j => (x j)^2) k 0 :=
        mul_le_mul_of_nonneg_left (bd_thin_square_le p hp hp1 x k 0) (sq_nonneg p)
      _ = _ := by rw [he]; ring
  change _ ≤ p * (bdThinIter p F (K+M) 0 - bdThinIter p F K 0)
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Nat.add_succ K M]
    linarith only [ih, step (K+M)]
```
