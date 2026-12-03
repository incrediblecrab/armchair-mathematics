import Mathlib

namespace Problem

def P : Prop := RiemannHypothesis


-- from e01/library/l00
theorem reflect_nontrivial_zero {s : ℂ} (hz : riemannZeta s = 0)
    (hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (h1 : s ≠ 1) :
    riemannZeta (1 - s) = 0 := by
  have hs : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hg : s.Gammaℝ ≠ 0 := by
    intro hg0
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hg0
    cases n with
    | zero => exact hs (by simpa using hn)
    | succ k => exact hnt ⟨k, by simpa [Nat.cast_succ, neg_mul] using hn⟩
  rw [riemannZeta_def_of_ne_zero hs] at hz
  have hc : completedRiemannZeta s = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right hg
  rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr (Ne.symm h1)),
    completedRiemannZeta_one_sub, hc, zero_div]

-- from e01/library/l01
theorem P_iff_right_half_strip :
    P ↔ ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  constructor
  · intro h s hhalf htop hz
    have hnt : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, rfl⟩
      norm_num [Complex.mul_re, Complex.add_re] at hhalf <;>
        linarith [show (0 : ℝ) ≤ n by positivity]
    have h1 : s ≠ 1 := by
      rintro rfl
      simpa using htop
    exact (ne_of_gt hhalf) (h s hz hnt h1)
  · intro h s hz hnt h1
    have upper : ∀ z : ℂ, riemannZeta z = 0 → z.re ≤ 1 / 2 := by
      intro z hzero
      apply le_of_not_gt
      intro hright
      have htop : z.re < 1 :=
        lt_of_not_ge (fun hge => riemannZeta_ne_zero_of_one_le_re hge hzero)
      exact h z hright htop hzero
    have href := upper (1 - s) (reflect_nontrivial_zero hz hnt h1)
    rw [Complex.sub_re, Complex.one_re] at href
    linarith [upper s hz]

theorem li_binomial_transform_bounds (b c : ℕ → ℝ)
    (hb : ∀ k, 0 ≤ b k)
    (hent : ∀ t : ℝ, 0 < t → Summable (fun k : ℕ => b (k + 1) * t ^ k))
    (hc0 : c 0 = 1)
    (hc : ∀ n : ℕ, c (n + 1) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * b (k + 1)) :
    (∀ n, 0 ≤ c n) ∧
      ∀ q : ℝ, 1 < q → ∃ C : ℝ, 1 ≤ C ∧ ∀ n, c n ≤ C * q ^ n := by
  constructor
  · intro n
    cases n with
    | zero => simp [hc0]
    | succ n =>
      rw [hc]
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (by positivity) (hb _))
  · intro q hq
    have hx : 0 < q - 1 := sub_pos.mpr hq
    have hq0 : 0 ≤ q := by linarith
    let x := q - 1
    have hx' : 0 < x := hx
    have hs := hent x⁻¹ (inv_pos.mpr hx')
    let C := max 1 (∑' k : ℕ, b (k + 1) * (x⁻¹) ^ k)
    have hC : 1 ≤ C := le_max_left _ _
    have hC0 : 0 ≤ C := by linarith
    have hbnd (k : ℕ) : b (k + 1) ≤ C * x ^ k := by
      have hterm : b (k + 1) * (x⁻¹) ^ k ≤ ∑' j : ℕ, b (j + 1) * (x⁻¹) ^ j := by
        first
        | exact hs.le_tsum k (fun j _ => mul_nonneg (hb _) (pow_nonneg (inv_nonneg.mpr hx'.le) _))
        | exact hs.le_tsum k (fun j => mul_nonneg (hb _) (pow_nonneg (inv_nonneg.mpr hx'.le) _))
      have h : b (k + 1) * (x⁻¹) ^ k ≤ C := hterm.trans (le_max_right _ _)
      rw [inv_pow, ← div_eq_mul_inv] at h
      exact (div_le_iff₀ (pow_pos hx' k)).mp h
    have hbin (n : ℕ) :
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k) = q ^ n := by
      simpa [x, mul_comm] using (add_pow x (1 : ℝ) n).symm
    refine ⟨C, hC, fun n => ?_⟩
    cases n with
    | zero => simpa [hc0] using hC
    | succ n =>
      rw [hc]
      calc
        _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (C * x ^ k) :=
          Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hbnd k) (by positivity))
        _ = C * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by ring)
        _ = C * q ^ n := by rw [hbin]
        _ ≤ C * q ^ (n + 1) := by
          apply mul_le_mul_of_nonneg_left _ hC0
          rw [pow_succ]
          exact le_mul_of_one_le_right (pow_nonneg hq0 n) hq.le



end Problem
