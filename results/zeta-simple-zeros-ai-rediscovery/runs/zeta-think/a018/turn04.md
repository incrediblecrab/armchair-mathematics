```lean
namespace EtaCrossings

open Complex Set MeasureTheory

private theorem accelerated_eta_step {s : ℂ} (hs : -1 < s.re) {a : ℝ} (ha : 0 < a) :
    ‖(a : ℂ)^(-s) - 2 * ((a+1 : ℝ) : ℂ)^(-s) + ((a+2 : ℝ) : ℂ)^(-s)‖ ≤
      (‖s‖ * (‖s+1‖ / (s+1).re)) *
        (a ^ (-(s+1).re) - (a+2) ^ (-(s+1).re)) := by
  by_cases hs0 : s = 0
  · subst s
    norm_num
  have hp : 0 < (s+1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have hp0 : -(s+1) ≠ 0 := neg_ne_zero.mpr (by
    intro h
    rw [h] at hp
    norm_num at hp)
  have hd {p : ℂ} (h : p ≠ 0) {x : ℝ} (hx : 0 < x) :
      HasDerivAt (fun y : ℝ => (y : ℂ)^p - ((y+1 : ℝ) : ℂ)^p)
        (p * ((x : ℂ)^(p-1) - ((x+1 : ℝ) : ℂ)^(p-1))) x := by
    have hx1 : 0 < x+1 := by linarith
    have d := hasDerivAt_ofReal_cpow_const hx1.ne' h
    have hi : HasDerivAt (fun y : ℝ => y+1) 1 x := by
      simpa using (hasDerivAt_id x).add_const (1 : ℝ)
    have d' : HasDerivAt (fun y : ℝ => ((y+1 : ℝ) : ℂ)^p)
        (p * ((x+1 : ℝ) : ℂ)^(p-1)) x := by
      first
      | simpa [Function.comp_def] using d.scomp x hi
      | simpa [Function.comp_def] using d.comp x hi
    rw [mul_sub]
    exact (hasDerivAt_ofReal_cpow_const hx.ne' h).sub d'
  let F := fun x : ℝ => (x : ℂ)^(-s) - ((x+1 : ℝ) : ℂ)^(-s)
  let G := fun x : ℝ => -s * ((x : ℂ)^(-(s+1)) - ((x+1 : ℝ) : ℂ)^(-(s+1)))
  let B := (‖s‖ * (‖s+1‖ / (s+1).re)) *
    (a ^ (-(s+1).re) - (a+2) ^ (-(s+1).re))
  have hab : a ≤ a+1 := by linarith
  have hxpos (x : ℝ) (hx : x ∈ uIcc a (a+1)) : 0 < x := by
    rw [uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have hD (x : ℝ) (hx : x ∈ uIcc a (a+1)) : HasDerivAt F (G x) x := by
    simpa only [F, G, show -(s+1) = -s-1 by ring] using
      hd (neg_ne_zero.mpr hs0) (hxpos x hx)
  have hcont : ContinuousOn G (uIcc a (a+1)) := by
    intro x hx
    exact (continuousAt_const.mul (hd hp0 (hxpos x hx)).continuousAt).continuousWithinAt
  have hbound (x : ℝ) (hx : x ∈ Icc a (a+1)) : ‖G x‖ ≤ B := by
    have h₁ : x ^ (-(s+1).re) ≤ a ^ (-(s+1).re) :=
      Real.rpow_le_rpow_of_nonpos ha hx.1 (neg_nonpos.mpr hp.le)
    have h₂ : (a+2) ^ (-(s+1).re) ≤ (x+1) ^ (-(s+1).re) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
        (neg_nonpos.mpr hp.le)
    have h := paired_term_bound (s := s+1) hp (ha.trans_le hx.1)
      (show x ≤ x+1 by linarith)
    calc
      ‖G x‖ = ‖s‖ * ‖(x : ℂ)^(-(s+1)) - ((x+1 : ℝ) : ℂ)^(-(s+1))‖ := by
        simp only [G, norm_mul, norm_neg]
      _ ≤ ‖s‖ * ((‖s+1‖ / (s+1).re) *
          (a ^ (-(s+1).re) - (a+2) ^ (-(s+1).re))) :=
        mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
          (sub_le_sub h₁ h₂) (div_nonneg (norm_nonneg _) hp.le))) (norm_nonneg _)
      _ = B := (mul_assoc _ _ _).symm
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hcont.intervalIntegrable
  have hseg : ‖F (a+1) - F a‖ ≤ B := by
    rw [← hFTC]
    calc
      _ ≤ ∫ x in a..a+1, ‖G x‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ _ in a..a+1, B := by
        apply intervalIntegral.integral_mono_on hab hcont.norm.intervalIntegrable
          intervalIntegrable_const
        intro x hx
        exact hbound x hx
      _ = B := by simp [intervalIntegral.integral_const, smul_eq_mul]
  have hform : F a - F (a+1) =
      (a : ℂ)^(-s) - 2 * ((a+1 : ℝ) : ℂ)^(-s) + ((a+2 : ℝ) : ℂ)^(-s) := by
    dsimp only [F]
    rw [show a+1+1 = a+2 by ring]
    ring
  rw [← hform, norm_sub_rev]
  exact hseg

set_option maxHeartbeats 1500000 in
theorem accelerated_eta_absolute_bound {s : ℂ} (hs : -1 < s.re) :
    Summable (fun j : ℕ =>
      ‖((2*j+1 : ℕ) : ℂ)^(-s) - 2 * ((2*j+2 : ℕ) : ℂ)^(-s) +
        ((2*j+3 : ℕ) : ℂ)^(-s)‖) ∧
    (∑' j : ℕ, ‖((2*j+1 : ℕ) : ℂ)^(-s) - 2 * ((2*j+2 : ℕ) : ℂ)^(-s) +
        ((2*j+3 : ℕ) : ℂ)^(-s)‖) ≤ ‖s‖ * (‖s+1‖ / (s+1).re) := by
  let f := fun j : ℕ =>
    ((2*j+1 : ℕ) : ℂ)^(-s) - 2 * ((2*j+2 : ℕ) : ℂ)^(-s) +
      ((2*j+3 : ℕ) : ℂ)^(-s)
  let C := ‖s‖ * (‖s+1‖ / (s+1).re)
  let x := fun j : ℕ => 2*(j : ℝ)+1
  let W := fun j : ℕ => x j ^ (-(s+1).re)
  change Summable (fun j => ‖f j‖) ∧ (∑' j, ‖f j‖) ≤ C
  have hp : 0 < (s+1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hp.le)
  have hx (j : ℕ) : 0 < x j := by dsimp [x]; positivity
  have hW (j : ℕ) : 0 ≤ W j := Real.rpow_nonneg (hx j).le _
  have hW0 : W 0 = 1 := by simp [W, x]
  have hterm (j : ℕ) : ‖f j‖ ≤ C * (W j - W (j+1)) := by
    have h₁ : (x j : ℂ) = ((2*j+1 : ℕ) : ℂ) := by
      dsimp only [x]; push_cast <;> ring
    have h₂ : ((x j+1 : ℝ) : ℂ) = ((2*j+2 : ℕ) : ℂ) := by
      dsimp only [x]; push_cast <;> ring
    have h₃ : ((x j+2 : ℝ) : ℂ) = ((2*j+3 : ℕ) : ℂ) := by
      dsimp only [x]; push_cast <;> ring
    have hnext : x (j+1) = x j+2 := by dsimp only [x]; push_cast <;> ring
    simpa only [f, C, W, hnext, h₁, h₂, h₃] using accelerated_eta_step hs (hx j)
  have hpartial (n : ℕ) : ∑ j ∈ Finset.range n, ‖f j‖ ≤ C*(1-W n) := by
    induction n with
    | zero => simp [hW0]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      calc
        _ ≤ C*(1-W n) + C*(W n - W (n+1)) := add_le_add ih (hterm n)
        _ = _ := by ring
  have hb (n : ℕ) : ∑ j ∈ Finset.range n, ‖f j‖ ≤ C :=
    (hpartial n).trans ((mul_le_mul_of_nonneg_left (sub_le_self 1 (hW n)) hC).trans_eq
      (mul_one C))
  have hnon (j : ℕ) : 0 ≤ ‖f j‖ := norm_nonneg _
  have hsum : Summable (fun j => ‖f j‖) := by
    first
    | exact summable_of_sum_range_le hnon hb
    | exact summable_of_sum_range_le hnon C hb
    | exact Real.summable_of_sum_range_le hnon hb
    | exact?
  exact ⟨hsum, le_of_tendsto hsum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hb)⟩

end EtaCrossings
```
