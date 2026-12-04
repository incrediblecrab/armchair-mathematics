```lean
open scoped BigOperators

theorem flag_complement_estimate
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (C Q : H →L[ℂ] H) (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖)
    (hid : ∀ x, Q (Q x) = Q x)
    (hinv : ∀ x, Q x = 0 → Q (C x) = 0) (x : H) :
    ‖Q (C x)‖ ≤ ‖C‖ * ‖Q x‖ := by
  have hk : Q (x - Q x) = 0 := by rw [map_sub, hid, sub_self]
  have he := hinv _ hk
  rw [map_sub, map_sub, sub_eq_zero] at he
  calc
    ‖Q (C x)‖ = ‖Q (C (Q x))‖ := congrArg norm he
    _ ≤ ‖C (Q x)‖ := hQ _
    _ ≤ ‖C‖ * ‖Q x‖ := C.le_opNorm _

theorem flag_power_weighted_tail_estimate
    (n r : ℕ) (g u v : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (hm : Monotone g)
    (htail : ∀ k < n,
      (∑ i ∈ Finset.range n, if k ≤ i then u i else 0) ≤
        ∑ i ∈ Finset.range n, if k ≤ i then v i else 0) :
    (∑ i ∈ Finset.range n, g i ^ r * u i) ≤
      ∑ i ∈ Finset.range n, g i ^ r * v i := by
  let d : ℕ → ℝ
    | 0 => g 0 ^ r
    | i + 1 => g (i + 1) ^ r - g i ^ r
  have hd (k : ℕ) : 0 ≤ d k := by
    cases k with
    | zero => exact pow_nonneg (hg 0) _
    | succ i =>
      exact sub_nonneg.mpr (pow_le_pow_left₀ (hg i) (hm (Nat.le_succ i)) _)
  have hsum (i : ℕ) : ∑ k ∈ Finset.range (i + 1), d k = g i ^ r := by
    induction i with
    | zero => simp [d]
    | succ i ih =>
      rw [Finset.sum_range_succ, ih]
      change g i ^ r + (g (i + 1) ^ r - g i ^ r) = _
      ring
  have hp (i : ℕ) (hi : i < n) :
      (∑ k ∈ Finset.range n, if k ≤ i then d k else 0) = g i ^ r := by
    have hs : (Finset.range n).filter (fun k => k ≤ i) = Finset.range (i + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, hs, hsum]
  have expand (z : ℕ → ℝ) :
      (∑ i ∈ Finset.range n, g i ^ r * z i) =
        ∑ k ∈ Finset.range n, d k *
          ∑ i ∈ Finset.range n, if k ≤ i then z i else 0 := by
    calc
      _ = ∑ i ∈ Finset.range n,
          (∑ k ∈ Finset.range n, if k ≤ i then d k else 0) * z i :=
        Finset.sum_congr rfl fun i hi => by rw [hp i (Finset.mem_range.mp hi)]
      _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases h : k ≤ i <;> simp [h]
  rw [expand u, expand v]
  exact Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_left (htail k (Finset.mem_range.mp hk)) (hd k)
```
