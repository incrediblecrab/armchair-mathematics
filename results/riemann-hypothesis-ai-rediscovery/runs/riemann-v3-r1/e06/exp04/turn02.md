```lean
open scoped BigOperators

theorem primitive_group_products {R : Type*} [AddCommMonoid R]
    (N : ℕ) (f : ℕ → ℕ → R) :
    (∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d), f k (k * d)) =
      ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ m.divisors, f k m := by
  classical
  simp only [← Finset.sum_sigma']
  apply Finset.sum_bij
    (fun (p : Σ _ : ℕ, ℕ) _ => (⟨p.2 * p.1, p.2⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨d, k⟩ hp
    obtain ⟨hd, hk⟩ := Finset.mem_sigma.mp hp
    have hd' := Finset.mem_Icc.mp hd
    have hk' := Finset.mem_Icc.mp hk
    have hpos : 0 < k * d := Nat.mul_pos hk'.1 hd'.1
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpos, (Nat.le_div_iff_mul_le hd'.1).mp hk'.2⟩,
       Nat.mem_divisors.mpr ⟨⟨d, rfl⟩, hpos.ne'⟩⟩
  · rintro ⟨d, k⟩ hp ⟨e, l⟩ _ he
    have he₂ := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) he
    have he₁ := congrArg (fun p : Σ _ : ℕ, ℕ => p.1) he
    change k = l at he₂
    change k * d = l * e at he₁
    subst l
    have hk : 0 < k := (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).2).1
    have hde : d = e := mul_left_cancel₀ hk.ne' he₁
    subst e
    rfl
  · rintro ⟨m, k⟩ hp
    obtain ⟨hm, hk⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hkm, hm0⟩ := Nat.mem_divisors.mp hk
    obtain ⟨d, rfl⟩ := hkm
    have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h => hm0 (by simp [h]))
    have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h => hm0 (by simp [h]))
    have htop : k * d ≤ N := (Finset.mem_Icc.mp hm).2
    have hdle : d ≤ k * d := by
      simpa only [one_mul] using Nat.mul_le_mul_right d hkpos
    exact ⟨⟨d, k⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_Icc.mpr ⟨hdpos, hdle.trans htop⟩,
       Finset.mem_Icc.mpr ⟨hkpos, (Nat.le_div_iff_mul_le hdpos).mpr htop⟩⟩, rfl⟩
  · intros
    rfl

theorem primitive_mu_divisor_sum (k : ℕ) :
    ∑ d ∈ k.divisors, ArithmeticFunction.moebius d =
      (if k = 1 then 1 else 0) := by
  suffices h : ∑ d ∈ k.divisors, ArithmeticFunction.moebius d =
      (1 : ArithmeticFunction ℤ) k by
    simpa [ArithmeticFunction.one_apply, eq_comm] using h
  first
  | exact?
  | rw [← ArithmeticFunction.coe_zeta_mul_moebius]
    exact?
  | rw [← ArithmeticFunction.moebius_mul_coe_zeta]
    exact?

theorem primitive_dilation_finite (x : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d),
      (ArithmeticFunction.moebius k : ℝ) * (x - (↑(k * d) : ℝ))) = x - 1 := by
  rw [primitive_group_products N (fun k m =>
    (ArithmeticFunction.moebius k : ℝ) * (x - (m : ℝ)))]
  have hs (m : ℕ) : (∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℝ)) =
      if m = 1 then 1 else 0 := by
    by_cases h : m = 1 <;> simp only [h, if_true, if_false] at * <;>
      exact_mod_cast (by simpa [h] using primitive_mu_divisor_sum m)
  simp_rw [← Finset.sum_mul, hs, ite_mul, one_mul, zero_mul]
  simp [Finset.mem_Icc, hN]
```
