```lean
open Filter

theorem hardy_tail_evaluation (c : ℕ → ℂ) {a z : ℂ} (ha : ‖a‖ < 1)
    {E : ℝ} (hb : ∀ N, (∑ k ∈ Finset.range N, ‖c k‖ ^ 2) ≤ E)
    (hz : HasSum (fun k : ℕ => c k * a ^ (k + 1)) z) :
    (1 - ‖a‖ ^ 2) * ‖z‖ ^ 2 ≤ E * ‖a‖ ^ 2 := by
  let u := ‖a‖ ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hu1 : u < 1 := by
    dsimp [u]
    nlinarith only [mul_pos (sub_pos.mpr ha) (show 0 < 1 + ‖a‖ by positivity)]
  have hk (k : ℕ) : (‖a‖ ^ (k + 1)) ^ 2 = u * u ^ k := by
    calc
      _ = (‖a‖ ^ 2) ^ (k + 1) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = _ := by dsimp [u]; rw [pow_succ, mul_comm]
  have hN (N : ℕ) :
      ‖∑ k ∈ Finset.range N, c k * a ^ (k + 1)‖ ^ 2 ≤
        E * ∑ k ∈ Finset.range N, u * u ^ k := by
    have hh := norm_sum_le (Finset.range N) (fun k => c k * a ^ (k + 1))
    simp only [norm_mul, norm_pow] at hh
    calc
      _ ≤ (∑ k ∈ Finset.range N, ‖c k‖ * ‖a‖ ^ (k + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hh 2
      _ ≤ _ := (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun k => ‖c k‖)
        (fun k => ‖a‖ ^ (k + 1))).trans (by
          simp_rw [hk]
          exact mul_le_mul_of_nonneg_right (hb N)
            (Finset.sum_nonneg (fun _ _ => mul_nonneg hu (pow_nonneg hu _))))
  have hg := ((hasSum_geometric_of_lt_one hu hu1).mul_left u).tendsto_sum_nat
  have h := le_of_tendsto_of_tendsto' (hz.tendsto_sum_nat.norm.pow 2)
    (tendsto_const_nhds.mul hg) hN
  have h' : ‖z‖ ^ 2 ≤ (E * u) / (1 - u) := by
    simpa [div_eq_mul_inv, mul_assoc] using h
  change (1 - u) * ‖z‖ ^ 2 ≤ E * u
  rw [mul_comm (1 - u)]
  exact (le_div_iff₀ (sub_pos.mpr hu1)).mp h'

-- A boundary zero imposes a cost even though it does not prevent cyclicity.
-- If F vanishes at least linearly on a radius, errors tending to zero require
-- the sums of absolute polynomial coefficients to grow at least as 1 / error.
theorem hardy_boundary_coefficient_cost (F : ℂ → ℂ) {u : ℂ} (hu : ‖u‖ = 1)
    {L E : ℝ} (hL : 1 ≤ L)
    (hvan : ∀ r : ℝ, 0 ≤ r → r < 1 → ‖F ((r : ℂ) * u)‖ ≤ L * (1 - r))
    (q c : ℕ → ℂ) (N : ℕ) (hq : q 0 = 1)
    (henergy : ∀ m, (∑ k ∈ Finset.range m, ‖c k‖ ^ 2) ≤ E)
    (hseries : ∀ r : ℝ, 0 ≤ r → r < 1 →
      HasSum (fun k : ℕ => c k * ((r : ℂ) * u) ^ (k + 1))
        ((∑ k ∈ Finset.range (N + 1), q k * ((r : ℂ) * u) ^ k) *
          F ((r : ℂ) * u) - 1)) :
    8 ≤ 27 * (L * ∑ k ∈ Finset.range (N + 1), ‖q k‖) * E := by
  let B := ∑ k ∈ Finset.range (N + 1), ‖q k‖
  have hB : 1 ≤ B := calc
    (1 : ℝ) = ‖q 0‖ := by rw [hq, norm_one]
    _ ≤ B := Finset.single_le_sum (fun k (_ : k ∈ Finset.range (N + 1)) => norm_nonneg (q k))
      (Finset.mem_range.mpr (show 0 < N + 1 by omega))
  let D := L * B
  have hD : 1 ≤ D := hL.trans (le_mul_of_one_le_right (by linarith : 0 ≤ L) hB)
  have hden : 0 < 3 * D := by linarith
  let r := 1 - 1 / (3 * D)
  have hr : 0 < r := sub_pos.mpr ((div_lt_one hden).mpr (by linarith))
  have hr1 : r < 1 := sub_lt_self _ (one_div_pos.mpr hden)
  have hscale : (1 - r) * (3 * D) = 1 := by
    dsimp only [r]
    rw [sub_sub_cancel, one_div, inv_mul_cancel₀ hden.ne']
  let a := (r : ℂ) * u
  have ha : ‖a‖ = r := by
    dsimp only [a]
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.le]
  let Q := ∑ k ∈ Finset.range (N + 1), q k * a ^ k
  have hQ : ‖Q‖ ≤ B := calc
    _ ≤ ∑ k ∈ Finset.range (N + 1), ‖q k * a ^ k‖ :=
      norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun k _ => by
      rw [norm_mul, norm_pow, ha]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.le hr1.le))
  have hsmall : ‖Q * F a‖ ≤ 1 / 3 := calc
    _ = _ := norm_mul _ _
    _ ≤ B * (L * (1 - r)) := mul_le_mul hQ (hvan r hr.le hr1) (norm_nonneg _) (by linarith)
    _ = _ := by
      have hh : (1 - r) * (3 * (L * B)) = 1 := hscale
      nlinarith only [hh]
  have haway : 2 / 3 ≤ ‖Q * F a - 1‖ := by
    have h := norm_sub_le (Q * F a - 1) (Q * F a)
    rw [show Q * F a - 1 - Q * F a = -(1 : ℂ) by ring, norm_neg, norm_one] at h
    linarith
  have hg := hardy_tail_evaluation c (a := a) (ha.trans_lt hr1) henergy (hseries r hr.le hr1)
  change (1 - ‖a‖ ^ 2) * ‖Q * F a - 1‖ ^ 2 ≤ E * ‖a‖ ^ 2 at hg
  rw [ha] at hg
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2/3) haway 2)
    (sub_nonneg.mpr (pow_le_one₀ hr.le hr1.le (n := 2)))
  have ht := hm.trans hg
  have hh : 2 * (1 - r) * r ^ 2 ≤ 1 - r ^ 2 := by
    nlinarith only [mul_nonneg (sq_nonneg (1 - r)) (show 0 ≤ 1 + 2*r by positivity)]
  have hcancel : (8 / 9 * (1 - r)) * r ^ 2 ≤ E * r ^ 2 := by nlinarith only [hh, ht]
  have hcost : 8 / 9 * (1 - r) ≤ E := by
    exact (le_of_mul_le_mul_right hcancel (pow_pos hr 2))
  change 8 ≤ 27 * D * E
  nlinarith only [mul_le_mul_of_nonneg_right hcost hden.le, hscale]
```
