```lean
open scoped BigOperators
open ArithmeticFunction

theorem bd_mu_product (d a : ℕ) :
    moebius (d * a) = if d.Coprime a then moebius d * moebius a else 0 := by
  by_cases h : d.Coprime a
  · rw [if_pos h]
    exact isMultiplicative_moebius.map_mul_of_coprime h
  · rw [if_neg h]
    apply moebius_eq_zero_of_not_squarefree
    intro hs
    have hg := hs (Nat.gcd d a)
      (Nat.mul_dvd_mul (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_right d a))
    apply h
    simpa [Nat.Coprime] using hg

noncomputable def bdRayMultiplicity (d a b : ℕ) : ℤ :=
  if d.Coprime a ∧ d.Coprime b then moebius d ^ 2 else 0

theorem bd_mu_ray_pair (d a b : ℕ) :
    moebius (d*a) * moebius (d*b) =
      (moebius a * moebius b) * bdRayMultiplicity d a b := by
  unfold bdRayMultiplicity
  rw [bd_mu_product d a, bd_mu_product d b]
  by_cases ha : d.Coprime a
  · by_cases hb : d.Coprime b
    · rw [if_pos ha, if_pos hb, if_pos (And.intro ha hb)]
      ring
    · rw [if_pos ha, if_neg hb, if_neg (fun h => hb h.2)]
      simp
  · rw [if_neg ha, if_neg (show ¬ (d.Coprime a ∧ d.Coprime b) from fun h => ha h.1)]
    simp

theorem bd_mu_ray_pair_real (d a b : ℕ) :
    (moebius (d*a) : ℝ) * (moebius (d*b) : ℝ) =
      ((moebius a : ℝ) * (moebius b : ℝ)) * (bdRayMultiplicity d a b : ℝ) := by
  simpa only [Int.cast_mul] using
    congrArg (fun z : ℤ => (z : ℝ)) (bd_mu_ray_pair d a b)

theorem bd_ray_no_cancellation (S : Finset ℕ) (a b : ℕ) (w : ℕ → ℝ)
    (hw : ∀ d ∈ S, 0 ≤ w d) :
    |∑ d ∈ S, (moebius (d*a) : ℝ) * (moebius (d*b) : ℝ) * w d| =
      ∑ d ∈ S, |(moebius (d*a) : ℝ) * (moebius (d*b) : ℝ)| * w d := by
  let C := (moebius a : ℝ) * (moebius b : ℝ)
  let M (d : ℕ) := (bdRayMultiplicity d a b : ℝ)
  have hM (d : ℕ) : 0 ≤ M d := by
    change 0 ≤ ((if d.Coprime a ∧ d.Coprime b then moebius d ^ 2 else 0 : ℤ) : ℝ)
    split <;> positivity
  have hfactor (d : ℕ) :
      (moebius (d*a) : ℝ) * (moebius (d*b) : ℝ) = C * M d :=
    bd_mu_ray_pair_real d a b
  have htotal : 0 ≤ ∑ d ∈ S, M d * w d :=
    Finset.sum_nonneg (fun d hd => mul_nonneg (hM d) (hw d hd))
  calc
    _ = |C * ∑ d ∈ S, M d * w d| := by
      simp only [Finset.mul_sum, hfactor, mul_assoc]
    _ = _ := by
      rw [abs_mul, abs_of_nonneg htotal, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      simp only [hfactor, abs_mul, abs_of_nonneg (hM d), mul_assoc]

theorem bd_primitive_ray_sum (S : Finset ℕ) {a b : ℕ} (hab : a.Coprime b)
    (w : ℕ → ℝ) :
    (∑ d ∈ S, (moebius (d*a) : ℝ) * (moebius (d*b) : ℝ) * w d) =
      (moebius (a*b) : ℝ) * ∑ d ∈ S, (bdRayMultiplicity d a b : ℝ) * w d := by
  rw [bd_mu_product a b, if_pos hab, Int.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [bd_mu_ray_pair_real, mul_assoc]
```
