```lean
open Filter Topology

theorem arcPair_multiplier_one (n : ℤ) (a : ℝ) :
    (2 : ℂ)⁻¹ * (fourier (-n) (a : AddCircle (1 : ℝ)) +
      fourier (-n) (-(a : AddCircle (1 : ℝ)))) =
      (Real.cos (2 * Real.pi * (n : ℝ) * a) : ℂ) := by
  change (2 : ℂ)⁻¹ * (fourier (-n) (a : AddCircle (1 : ℝ)) +
    fourier (-n) ((-a : ℝ) : AddCircle (1 : ℝ))) = _
  rw [fourier_coe_apply, fourier_coe_apply, Complex.ofReal_cos]
  push_cast
  unfold Complex.cos
  ring_nf

theorem dyadic_arcPair_attenuates (k : ℕ) (n : ℤ)
    (hl : 2 ^ k ≤ n.natAbs) (hu : n.natAbs < 2 ^ (k + 1)) :
    let a : ℝ := 1 / (6 * (2 : ℝ) ^ k)
    ‖(2 : ℂ)⁻¹ * (fourier (-n) (a : AddCircle (1 : ℝ)) +
      fourier (-n) (-(a : AddCircle (1 : ℝ))))‖ ≤ 1 / 2 := by
  let a : ℝ := 1 / (6 * (2 : ℝ) ^ k)
  let θ := 2 * Real.pi * (n : ℝ) * a
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have hn : (n.natAbs : ℝ) = |(n : ℝ)| := by
    cases n with
    | ofNat m => simp
    | negSucc m =>
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      simp
      rw [abs_of_nonpos (show -1 + -(m : ℝ) ≤ 0 by linarith)]
      ring
  have he : |θ| = (Real.pi / 3) * (n.natAbs : ℝ) / (2 : ℝ) ^ k := by
    change |(2 * Real.pi * (n : ℝ)) * a| = _
    rw [abs_mul, abs_of_nonneg ha, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), ← hn]
    dsimp [a]
    ring
  have h₁ : Real.pi / 3 ≤ |θ| := by
    rw [he, le_div_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity)
  have h₂ : |θ| ≤ Real.pi - Real.pi / 3 := by
    have hu' : n.natAbs ≤ 2 ^ k * 2 := by simpa only [pow_succ] using hu.le
    have hcast : (n.natAbs : ℝ) ≤ (2 : ℝ) ^ k * 2 := by exact_mod_cast hu'
    rw [he, div_le_iff₀ hp]
    calc
      Real.pi / 3 * (n.natAbs : ℝ) ≤ Real.pi / 3 * ((2 : ℝ) ^ k * 2) :=
        mul_le_mul_of_nonneg_left hcast (by positivity)
      _ = _ := by ring
  have hπ : Real.pi - Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hmax := Real.cos_le_cos_of_nonneg_of_le_pi
    (by positivity : 0 ≤ Real.pi / 3) (h₂.trans hπ) h₁
  have hmin := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) hπ h₂
  rw [Real.cos_pi_sub, Real.cos_pi_div_three] at hmin
  rw [Real.cos_pi_div_three] at hmax
  change ‖(2 : ℂ)⁻¹ * (fourier (-n) (a : AddCircle (1 : ℝ)) +
    fourier (-n) (-(a : AddCircle (1 : ℝ))))‖ ≤ _
  rw [arcPair_multiplier_one, Complex.norm_real, Real.norm_eq_abs]
  change |Real.cos θ| ≤ 1 / 2
  rw [← Real.cos_abs θ]
  exact abs_le.mpr ⟨hmin, hmax⟩

theorem summable_int_of_dyadic_shell_bound (b : ℤ → ℝ) (C : ℝ) (K : ℕ)
    (hC : 0 ≤ C) (hb : ∀ n, 0 ≤ b n)
    (hs : ∀ k ≥ K, ∀ n : ℤ, 2 ^ k ≤ n.natAbs → n.natAbs < 2 ^ (k + 1) →
      b n ≤ C * (1 / 2 : ℝ) ^ (3 * k)) : Summable b := by
  have half (u : ℕ → ℤ) (hu : ∀ n, (u n).natAbs = n) :
      Summable (fun n => b (u n)) := by
    have hg := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (4 * C)
    apply Summable.of_norm_bounded_eventually hg
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (2 ^ K : ℕ)] with n hn
    have hn0 : n ≠ 0 := by
      have hp : 0 < (2 : ℕ) ^ K := by positivity
      omega
    let k := n.log2
    have hl : 2 ^ k ≤ n := Nat.log2_self_le hn0
    have hh : n < 2 ^ (k + 1) := Nat.lt_log2_self
    have hk : K ≤ k := by
      by_contra! h
      have ht : (2 : ℕ) ^ (k + 1) ≤ 2 ^ K :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hcast : (n : ℝ) ≤ (2 : ℝ) ^ k * 2 := by
      have h : n ≤ 2 ^ k * 2 := by simpa only [pow_succ] using hh.le
      exact_mod_cast h
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hrate : (1 / 2 : ℝ) ^ (2 * k) ≤ 4 / (n : ℝ) ^ 2 := by
      have he : (1 / 2 : ℝ) ^ (2 * k) = 1 / ((2 : ℝ) ^ k) ^ 2 := by
        rw [Nat.mul_comm 2 k, pow_mul]
        simp only [one_div, inv_pow]
      rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
      have h := pow_le_pow_left₀ hnpos.le hcast 2
      nlinarith
    have hmon : (1 / 2 : ℝ) ^ (3 * k) ≤ (1 / 2 : ℝ) ^ (2 * k) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb _)]
    calc
      b (u n) ≤ C * (1 / 2 : ℝ) ^ (3 * k) :=
        hs k hk (u n) (by rwa [hu]) (by rwa [hu])
      _ ≤ C * (4 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hmon.trans hrate) hC
      _ = _ := by change _ = 4 * C * (1 / (n : ℝ) ^ 2); ring
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨half (fun n => (n : ℤ)) (fun _ => rfl),
     half (fun n => -(n : ℤ)) (fun n => by simp)⟩
```
