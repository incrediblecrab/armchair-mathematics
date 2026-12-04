```lean
namespace SyndromePacking

def cap (D n : ℕ) : ℕ := (n - 1) + ∑ j ∈ Finset.range D, (n - 2^j)

theorem cap_step (D n : ℕ) : cap (D+1) n = cap D n + (n - 2^D) := by
  simp [cap, Finset.sum_range_succ, Nat.add_assoc]

theorem cap_exact (D n : ℕ) (hn : 2^D ≤ n) :
    cap D n + 2^D = (D+1)*n := by
  induction D with
  | zero =>
    simp only [cap, Finset.range_zero, Finset.sum_empty, Nat.add_zero, pow_zero,
      Nat.zero_add, one_mul] at *
    omega
  | succ D ih =>
    rw [pow_succ] at hn
    have h := ih (by omega)
    rw [cap_step, pow_succ, Nat.succ_mul (D+1) n]
    omega

theorem cap_shell (D n : ℕ) (hn : 2^D ≤ n) :
    cap (D+1) n + 2^(D+1) = (D+2)*n := by
  have h := cap_exact D n hn
  rw [cap_step, pow_succ, Nat.succ_mul (D+1) n]
  omega

theorem cap_strict (D n : ℕ) (hp : 0 < n) (hn : n < 2^D) :
    cap D n < D*n := by
  induction D with
  | zero => simp only [pow_zero] at hn; omega
  | succ D ih =>
    rw [pow_succ] at hn
    rw [Nat.succ_mul]
    by_cases h : n < 2^D
    · have hh := ih h
      rw [cap_step]
      omega
    · have hh := cap_shell D n (by omega)
      rw [pow_succ, Nat.succ_mul (D+1) n, Nat.succ_mul D n] at hh
      omega

theorem local_dyadic (k n : ℕ) (hp : 0 < n)
    (h : ∀ D, n ≤ 2^D → (2*k)*n ≤ 2*cap D n) : 2^k ≤ n := by
  by_contra! hn
  have hc := cap_strict k n hp hn
  have hh := h k hn.le
  rw [Nat.mul_assoc] at hh
  omega

theorem local_dyadic_extra (k n : ℕ) (hp : 0 < n)
    (h : ∀ D, n ≤ 2^D → (2*k+1)*n ≤ 2*cap D n) : 4*2^k ≤ 3*n := by
  have hn := local_dyadic k n hp (fun D hD =>
    (Nat.mul_le_mul_right n (Nat.le_succ (2*k))).trans (h D hD))
  by_cases hu : n ≤ 2^(k+1)
  · have hc := cap_shell k n hn
    have hh := h (k+1) hu
    rw [Nat.add_mul, one_mul, Nat.mul_assoc] at hh
    rw [pow_succ, Nat.add_mul] at hc
    omega
  · rw [pow_succ] at hu
    omega

/-- At rank `k+4`, take `K` to consist of `2*(k+4)-1` coordinates
partitioned into two independent sets. A rising cell for `i` has exit
budget seven on `K` if `i ∈ K`, but only six otherwise. The internal
edge cap for the two sets then gives the hypothesis `hcap`. -/
theorem near_double_basis_charge {I : Type} [DecidableEq I] (k : ℕ)
    (T K : Finset I) (hKT : K ⊆ T) (hK : K.card = 2*k+7)
    (R : I → ℕ) (hpos : ∀ i ∈ T, 0 < R i)
    (hbudget : (∑ i ∈ T, R i) ≤ 32*2^k)
    (hcap : ∀ i ∈ T, ∀ D, R i ≤ 2^D →
      K.card * R i ≤ (if i ∈ K then 7 else 6) * R i + 2*cap D (R i)) :
    4*T.card ≤ 96 + K.card := by
  classical
  have hh (i) (hi : i ∈ T) :
      4*2^k ≤ 3*R i + (if i ∈ K then 2^k else 0) := by
    by_cases hm : i ∈ K
    · have h := local_dyadic k (R i) (hpos i hi) (by
        intro D hD
        have h := hcap i hi D hD
        rw [hK, if_pos hm, Nat.add_mul] at h
        omega)
      rw [if_pos hm]
      omega
    · rw [if_neg hm, Nat.add_zero]
      apply local_dyadic_extra k (R i) (hpos i hi)
      intro D hD
      have h := hcap i hi D hD
      rw [hK, if_neg hm, Nat.add_mul] at h
      rw [Nat.add_mul, one_mul]
      omega
  have hfilter : T.filter (fun i => i ∈ K) = K := by
    ext i
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨hKT h, h⟩⟩
  have hcount : (∑ i ∈ T, if i ∈ K then 2^k else 0) = K.card * 2^k := by
    rw [← Finset.sum_filter, hfilter]
    simp
  have hf : (4*T.card)*2^k ≤ (96+K.card)*2^k := by
    calc
      _ = ∑ _i ∈ T, 4*2^k := by simp; ring
      _ ≤ ∑ i ∈ T, (3*R i + (if i ∈ K then 2^k else 0)) := Finset.sum_le_sum hh
      _ = 3*(∑ i ∈ T, R i) + K.card*2^k := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcount]
      _ ≤ 3*(32*2^k) + K.card*2^k :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 3 hbudget) _
      _ = _ := by ring
  by_contra! h
  exact (Nat.mul_lt_mul_of_pos_right h (show 0 < 2^k by positivity)).not_ge hf

end SyndromePacking
```
