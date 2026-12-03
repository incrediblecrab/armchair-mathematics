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

private theorem li_pow_step (x : ℝ) (hx : 0 ≤ x) (B : ℕ) :
    (x + (B : ℝ)) * x ^ B ≤ x * (x + 1) ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    simp only [Nat.cast_succ, pow_succ]
    have h : (x + ((B : ℝ) + 1)) * x ≤ (x + (B : ℝ)) * (x + 1) := by
      nlinarith only [Nat.cast_nonneg (α := ℝ) B]
    calc
      _ = ((x + ((B : ℝ) + 1)) * x) * x ^ B := by ring
      _ ≤ ((x + (B : ℝ)) * (x + 1)) * x ^ B :=
        mul_le_mul_of_nonneg_right h (pow_nonneg hx B)
      _ = ((x + (B : ℝ)) * x ^ B) * (x + 1) := by ring
      _ ≤ (x * (x + 1) ^ B) * (x + 1) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      _ = _ := by ring

theorem li_partial_mass_bound (a c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hc0 : c 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 1) * c (n + 1) =
      ∑ k ∈ Finset.range (n + 1), c k * a (n - k))
    (B n : ℕ) (hB : ∀ j < n, a j ≤ (B : ℝ)) :
    (∑ k ∈ Finset.range (n + 1), c k) ≤ ((n : ℝ) + 1) ^ B := by
  induction n with
  | zero => simp [hc0]
  | succ n ih =>
    let S := ∑ k ∈ Finset.range (n + 1), c k
    have hprev : S ≤ ((n : ℝ) + 1) ^ B := ih (fun j hj => hB j (by omega))
    have hstep : ((n : ℝ) + 1) * c (n + 1) ≤ S * (B : ℝ) := by
      dsimp only [S]
      rw [hrec, Finset.sum_mul]
      exact Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (hB (n - k) (by omega)) (hc k))
    rw [Finset.sum_range_succ, Nat.cast_succ]
    change S + c (n + 1) ≤ ((n : ℝ) + 1 + 1) ^ B
    have htotal : ((n : ℝ) + 1) * (S + c (n + 1)) ≤
        ((n : ℝ) + 1) * ((n : ℝ) + 1 + 1) ^ B := calc
      _ ≤ ((n : ℝ) + 1 + B) * S := by nlinarith only [hstep]
      _ ≤ ((n : ℝ) + 1 + B) * ((n : ℝ) + 1) ^ B :=
        mul_le_mul_of_nonneg_left hprev (by positivity)
      _ ≤ _ := li_pow_step ((n : ℝ) + 1) (by positivity) B
    exact le_of_mul_le_mul_left htotal (by positivity)

theorem li_large_coefficient_of_mass (a c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hc0 : c 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 1) * c (n + 1) =
      ∑ k ∈ Finset.range (n + 1), c k * a (n - k))
    (B n : ℕ) (hmass : ((n : ℝ) + 1) ^ B < ∑ k ∈ Finset.range (n + 1), c k) :
    ∃ j < n, (B : ℝ) < a j := by
  by_contra! h
  exact (not_lt_of_ge (li_partial_mass_bound a c hc hc0 hrec B n h)) hmass



end Problem
