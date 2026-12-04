```lean
open scoped BigOperators
open ArithmeticFunction

theorem bd_mu_product (d a : ℕ) :
    moebius (d * a) = if d.Coprime a then moebius d * moebius a else 0 := by
  by_cases h : d.Coprime a
  · rw [if_pos h]
    have hm : IsMultiplicative moebius := by
      first | exact isMultiplicative_moebius | exact?
    first | exact hm.map_mul_of_coprime h | exact hm.2 h | exact?
  · rw [if_neg h]
    have hs : ¬ Squarefree (d * a) := by
      intro hs
      have hg := hs (Nat.gcd d a)
        (Nat.mul_dvd_mul (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_right d a))
      apply h
      simpa [Nat.Coprime] using hg
    first
    | exact moebius_eq_zero_of_not_squarefree hs
    | exact moebius_eq_zero_iff_not_squarefree.mpr hs
    | exact?

theorem bd_ray_no_cancellation (S : Finset ℕ) (a b : ℕ) (w : ℕ → ℝ)
    (hw : ∀ d ∈ S, 0 ≤ w d) :
    |∑ d ∈ S, (moebius (d*a) : ℝ) * (moebius (d*b) : ℝ) * w d| =
      ∑ d ∈ S, |(moebius (d*a) : ℝ) * (moebius (d*b) : ℝ)| * w d := by
  classical
  let C := (moebius a : ℝ) * (moebius b : ℝ)
  let M (d : ℕ) : ℝ := if d.Coprime a ∧ d.Coprime b then (moebius d : ℝ)^2 else 0
  have hM (d : ℕ) : 0 ≤ M d := by
    dsimp only [M]
    split <;> positivity
  have hfactor (d : ℕ) :
      (moebius (d*a) : ℝ) * (moebius (d*b) : ℝ) = C * M d := by
    rw [bd_mu_product d a, bd_mu_product d b]
    by_cases ha : d.Coprime a <;> by_cases hb : d.Coprime b <;>
      simp [C, M, ha, hb] <;> ring
  have htotal : 0 ≤ ∑ d ∈ S, M d * w d :=
    Finset.sum_nonneg (fun d hd => mul_nonneg (hM d) (hw d hd))
  calc
    _ = |C * ∑ d ∈ S, M d * w d| := by
      simp only [Finset.mul_sum, hfactor, mul_assoc]
    _ = _ := by
      rw [abs_mul, abs_of_nonneg htotal, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      simp only [hfactor, abs_mul, abs_of_nonneg (hM d), mul_assoc]
```
