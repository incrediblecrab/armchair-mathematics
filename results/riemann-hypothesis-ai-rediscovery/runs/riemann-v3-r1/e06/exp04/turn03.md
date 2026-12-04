```lean
open scoped BigOperators

theorem primitive_group_products {R : Type*} [AddCommMonoid R]
    (N : ℕ) (f : ℕ → ℕ → R) :
    (∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d), f k (k * d)) =
      ∑ m ∈ Finset.Icc 1 N, ∑ k ∈ m.divisors, f k m := by
  classical
  let S := (Finset.Icc 1 N).sigma (fun d => Finset.Icc 1 (N / d))
  let T := (Finset.Icc 1 N).sigma (fun m => m.divisors)
  calc
    _ = ∑ p ∈ S, f p.2 (p.2 * p.1) := by
      dsimp only [S]
      first | rw [Finset.sum_sigma] | rw [Finset.sum_sigma']
    _ = ∑ p ∈ T, f p.2 p.1 := by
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
    _ = _ := by
      dsimp only [T]
      first | rw [Finset.sum_sigma] | rw [Finset.sum_sigma']

theorem primitive_mu_divisor_sum (k : ℕ) :
    ∑ d ∈ k.divisors, ArithmeticFunction.moebius d =
      (if k = 1 then 1 else 0) := by
  suffices h : ∑ d ∈ k.divisors, ArithmeticFunction.moebius d =
      (1 : ArithmeticFunction ℤ) k by
    simpa [ArithmeticFunction.one_apply, eq_comm] using h
  rw [← ArithmeticFunction.coe_zeta_mul_moebius]
  exact Eq.symm ArithmeticFunction.coe_zeta_mul_apply

theorem primitive_dilation_finite (x : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (∑ d ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 (N / d),
      (ArithmeticFunction.moebius k : ℝ) * (x - (↑(k * d) : ℝ))) = x - 1 := by
  rw [primitive_group_products N (fun k m =>
    (ArithmeticFunction.moebius k : ℝ) * (x - (m : ℝ)))]
  have hs (m : ℕ) : (∑ k ∈ m.divisors, (ArithmeticFunction.moebius k : ℝ)) =
      if m = 1 then 1 else 0 := by
    by_cases hm : m = 1
    · subst m
      simp
    · rw [if_neg hm]
      exact_mod_cast (show (∑ k ∈ m.divisors, ArithmeticFunction.moebius k) = (0 : ℤ) by
        rw [primitive_mu_divisor_sum, if_neg hm])
  simp_rw [← Finset.sum_mul, hs, ite_mul, one_mul, zero_mul]
  simp [Finset.mem_Icc, hN]

noncomputable def smoothedMob (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius k : ℝ) * (x - k)

theorem primitive_signed_dilation {x : ℝ} (hx : 1 ≤ x) :
    (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (d : ℝ) * smoothedMob (x / d)) = x - 1 := by
  have hx0 : 0 ≤ x := by linarith
  have hN : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by simpa using hx)
  rw [← primitive_dilation_finite x ⌊x⌋₊ hN]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hdp : 0 < (d : ℝ) := by exact_mod_cast hdpos
  have hcut : ⌊x / d⌋₊ = ⌊x⌋₊ / d := by
    apply Nat.le_antisymm
    · apply (Nat.le_div_iff_mul_le hdpos).2
      apply (Nat.le_floor_iff hx0).2
      push_cast
      exact (le_div_iff₀ hdp).mp (Nat.floor_le (div_nonneg hx0 hdp.le))
    · apply (Nat.le_floor_iff (div_nonneg hx0 hdp.le)).2
      apply (le_div_iff₀ hdp).2
      have hh := (Nat.le_floor_iff hx0).mp (Nat.div_mul_le_self ⌊x⌋₊ d)
      simpa only [Nat.cast_mul] using hh
  rw [smoothedMob, hcut, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  field_simp [hdp.ne'] <;> ring
```
