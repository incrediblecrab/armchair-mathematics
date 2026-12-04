```lean
open scoped BigOperators
open ArithmeticFunction

theorem bd_divisor_indicator (v : ℕ → ℝ)
    (hv : ∀ k : ℕ, 0 < k → (∑ r ∈ k.divisors, v r) = if k = 1 then 1 else 0)
    {d g N : ℕ} (hd : 0 < d) (hg : 0 < g) (hgN : g ≤ N) :
    (∑ r ∈ Finset.Icc 1 N, if d*r ∣ g then v r else 0) =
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
        have hmul := (Finset.mem_filter.mp hr).2
        exact Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hd).mp hmul, hk.ne'⟩
      · intro hr
        have hrk := (Nat.mem_divisors.mp hr).1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hrk hk, (Nat.le_of_dvd hk hrk).trans hkN⟩,
            Nat.mul_dvd_mul_left d hrk⟩
    calc
      _ = ∑ r ∈ (Finset.Icc 1 N).filter (fun r => d*r ∣ d*k), v r := by
        rw [Finset.sum_filter]
      _ = if k = 1 then 1 else 0 := by rw [hf, hv k hk]
      _ = _ := by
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
    (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N) (x v : ℕ → ℝ)
    (hv : ∀ k : ℕ, 0 < k → (∑ r ∈ k.divisors, v r) = if k = 1 then 1 else 0) :
    (∑ m ∈ S, ∑ n ∈ S, if m.gcd n = d then x m * x n else 0) =
      ∑ r ∈ Finset.Icc 1 N, v r * (∑ n ∈ S, if d*r ∣ n then x n else 0)^2 := by
  let R := Finset.Icc 1 N
  let y (r n : ℕ) := if d*r ∣ n then x n else 0
  have term (m n r : ℕ) :
      (if d*r ∣ m.gcd n then v r else 0) * (x m * x n) =
        v r * (y r m * y r n) := by
    by_cases hm : d*r ∣ m <;> by_cases hn : d*r ∣ n <;>
      simp [y, Nat.dvd_gcd_iff, hm, hn]
  have entry (m : ℕ) (hm : m ∈ S) (n : ℕ) :
      (if m.gcd n = d then x m * x n else 0) =
        ∑ r ∈ R, v r * (y r m * y r n) := by
    have hm' := hS m hm
    have hdiv := Nat.gcd_dvd_left m n
    have h := bd_divisor_indicator v hv hd (Nat.pos_of_dvd_of_pos hdiv hm'.1)
      ((Nat.le_of_dvd hm'.1 hdiv).trans hm'.2)
    calc
      _ = (if m.gcd n = d then (1:ℝ) else 0) * (x m * x n) := by split <;> simp
      _ = _ := by rw [← h, Finset.sum_mul]; simp only [term, R]
  calc
    _ = ∑ m ∈ S, ∑ n ∈ S, ∑ r ∈ R, v r * (y r m * y r n) :=
      Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n _ => entry m hm n
    _ = ∑ m ∈ S, ∑ r ∈ R, ∑ n ∈ S, v r * (y r m * y r n) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r ∈ R, ∑ m ∈ S, ∑ n ∈ S, v r * (y r m * y r n) := Finset.sum_comm
    _ = _ := by simp only [pow_two, Finset.sum_mul, Finset.mul_sum, R, y]

theorem bd_mobius_divisor_indicator (k : ℕ) (_hk : 0 < k) :
    (∑ r ∈ k.divisors, (moebius r : ℝ)) = if k = 1 then 1 else 0 := by
  have hi : (∑ r ∈ k.divisors, moebius r) = if k = 1 then (1 : ℤ) else 0 := by
    first
    | exact sum_moebius_eq k
    | exact sum_moebius_eq
    | exact?
  simpa only [Int.cast_sum, apply_ite (fun z : ℤ => (z : ℝ)), Int.cast_one, Int.cast_zero]
    using congrArg (fun z : ℤ => (z : ℝ)) hi
```
