```lean
open scoped BigOperators
open ArithmeticFunction

theorem bd_mu_divisors (k : ℕ) :
    (∑ r ∈ k.divisors, (moebius r : ℝ)) = if k = 1 then 1 else 0 := by
  have hi : (∑ r ∈ k.divisors, moebius r) = if k = 1 then (1 : ℤ) else 0 := by
    first
    | by_cases h : k = 1
      · simp [h]
      · rw [if_neg h]
        exact?
    | have h : (∑ r ∈ k.divisors, moebius r) = (1 : ArithmeticFunction ℤ) k := by
        first
        | exact?
        | have hm : moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 := by
            first | exact moebius_mul_coe_zeta | exact? | simp
          rw [← hm]
          symm
          first | exact mul_coe_zeta_apply _ _ | exact? | simp
      simpa only [ArithmeticFunction.one_apply] using h
  simpa only [Int.cast_sum, apply_ite (fun z : ℤ => (z : ℝ)), Int.cast_one, Int.cast_zero]
    using congrArg (fun z : ℤ => (z : ℝ)) hi

theorem bd_mu_exact_divisor {d g N : ℕ} (hd : 0 < d) (hg : 0 < g) (hgN : g ≤ N) :
    (∑ r ∈ Finset.Icc 1 N, if d*r ∣ g then (moebius r : ℝ) else 0) =
      if g = d then 1 else 0 := by
  by_cases h : d ∣ g
  · obtain ⟨k, rfl⟩ := h
    have hk : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      simp [this] at hg
    have hkN : k ≤ N := (Nat.le_of_dvd hg (dvd_mul_left k d)).trans hgN
    have hf : (Finset.Icc 1 N).filter (fun r => d*r ∣ d*k) = k.divisors := by
      ext r
      constructor
      · intro hr
        exact Nat.mem_divisors.mpr
          ⟨(Nat.mul_dvd_mul_iff_left hd).mp (Finset.mem_filter.mp hr).2, hk.ne'⟩
      · intro hr
        have hrk := (Nat.mem_divisors.mp hr).1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hrk hk, (Nat.le_of_dvd hk hrk).trans hkN⟩,
            Nat.mul_dvd_mul_left d hrk⟩
    rw [← Finset.sum_filter, hf, bd_mu_divisors]
    by_cases hk1 : k = 1
    · simp [hk1]
    · have hne : d*k ≠ d := by
        have hh := Nat.mul_lt_mul_of_pos_left (show 1 < k by omega) hd
        simpa only [Nat.mul_one] using hh.ne'
      simp [hk1, hne]
  · have he (r : ℕ) : ¬ d*r ∣ g := fun hrg => h ((dvd_mul_right d r).trans hrg)
    have hne : g ≠ d := by rintro rfl; exact h dvd_rfl
    simp [he, hne]

theorem bd_signed_gcd_layer (S : Finset ℕ) {N d : ℕ} (hd : 0 < d)
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N) (x : ℕ → ℝ) :
    (∑ m ∈ S, ∑ n ∈ S, if m.gcd n = d then x m * x n else 0) =
      ∑ r ∈ Finset.Icc 1 N, (moebius r : ℝ) *
        (∑ n ∈ S, if d*r ∣ n then x n else 0)^2 := by
  let R := Finset.Icc 1 N
  let y (r n : ℕ) := if d*r ∣ n then x n else 0
  have term (m n r : ℕ) :
      (if d*r ∣ m.gcd n then (moebius r : ℝ) else 0) * (x m * x n) =
        (moebius r : ℝ) * (y r m * y r n) := by
    by_cases hm : d*r ∣ m <;> by_cases hn : d*r ∣ n <;>
      simp [y, Nat.dvd_gcd_iff, hm, hn]
  have entry (m : ℕ) (hm : m ∈ S) (n : ℕ) :
      (if m.gcd n = d then x m * x n else 0) =
        ∑ r ∈ R, (moebius r : ℝ) * (y r m * y r n) := by
    have hm' := hS m hm
    have hdiv := Nat.gcd_dvd_left m n
    have h := bd_mu_exact_divisor hd (Nat.pos_of_dvd_of_pos hdiv hm'.1)
      ((Nat.le_of_dvd hm'.1 hdiv).trans hm'.2)
    calc
      _ = (if m.gcd n = d then (1:ℝ) else 0) * (x m * x n) := by split <;> simp
      _ = _ := by rw [← h, Finset.sum_mul]; simp only [term, R]
  calc
    _ = ∑ m ∈ S, ∑ n ∈ S, ∑ r ∈ R, (moebius r : ℝ) * (y r m * y r n) :=
      Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n _ => entry m hm n
    _ = ∑ m ∈ S, ∑ r ∈ R, ∑ n ∈ S, (moebius r : ℝ) * (y r m * y r n) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r ∈ R, ∑ m ∈ S, ∑ n ∈ S, (moebius r : ℝ) * (y r m * y r n) := Finset.sum_comm
    _ = _ := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum, R, y]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro n _
      ac_rfl
```
