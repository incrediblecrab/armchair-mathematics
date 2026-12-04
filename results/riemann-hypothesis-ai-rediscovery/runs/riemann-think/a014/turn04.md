```lean
open Filter
open scoped Topology BigOperators

noncomputable def dyadicBinomialPeak (K n : ℕ) : ℂ :=
  (((Real.cos (Real.pi * (Real.log (n : ℝ) / Real.log 2)) ^ 2) ^ (K + 1) : ℝ) : ℂ)

/-- The finite cosine-power filters satisfy all four weight hypotheses of
`dyadic_eta_peak_extraction`, uniformly in their degree. -/
set_option maxHeartbeats 2000000 in
theorem dyadicBinomialPeak_bounds :
    (∀ K n, ‖dyadicBinomialPeak K n‖ ≤ 1) ∧
    (∀ K j : ℕ, (∑ n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j),
      ‖dyadicBinomialPeak K (2*n) - dyadicBinomialPeak K (2*n+1)‖) ≤ 2) ∧
    (∀ j n : ℕ, n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j) →
      Tendsto (fun K => dyadicBinomialPeak K (2*n)) atTop
        (𝓝 (if n = 2 ^ j then 1 else 0))) ∧
    (∀ j n : ℕ, n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j) →
      Tendsto (fun K => dyadicBinomialPeak K (2*n+1)) atTop (𝓝 0)) := by
  classical
  let L (n : ℕ) := Real.log (n : ℝ) / Real.log 2
  let θ (d n : ℕ) := Real.pi * (L n - (d : ℝ))
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL (d : ℕ) : L (2 ^ d) = (d : ℝ) := by
    simp only [L, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    field_simp [hl.ne']
  have hleft (d : ℕ) : θ d (2 ^ d) = 0 := by simp [θ, hL]
  have hright (d : ℕ) : θ d (2 ^ (d+1)) = Real.pi := by
    rw [θ, hL, Nat.cast_succ]
    ring
  have hslt (d : ℕ) {n m : ℕ} (hn : 0 < n) (hnm : n < m) : θ d n < θ d m := by
    have h := Real.log_lt_log (show (0 : ℝ) < n by exact_mod_cast hn)
      (show (n : ℝ) < m by exact_mod_cast hnm)
    exact mul_lt_mul_of_pos_left
      (sub_lt_sub_right (div_lt_div_of_pos_right h hl) _) Real.pi_pos
  have hsle (d : ℕ) {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) : θ d n ≤ θ d m := by
    rcases lt_or_eq_of_le hnm with h | rfl
    · exact (hslt d hn h).le
    · exact le_rfl
  have periodic (u : ℝ) (d : ℕ) :
      Real.cos (Real.pi * (u + (d : ℝ))) ^ 2 = Real.cos (Real.pi * u) ^ 2 := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.cast_succ, show Real.pi * (u + ((d : ℝ) + 1)) =
        Real.pi * (u + d) + Real.pi by ring, Real.cos_add_pi]
      simpa [pow_two] using ih
  have hloc (K d n : ℕ) : dyadicBinomialPeak K n =
      (↑((Real.cos (θ d n) ^ 2) ^ (K+1)) : ℂ) := by
    have he : Real.cos (Real.pi * L n) ^ 2 = Real.cos (θ d n) ^ 2 := by
      simpa only [θ, sub_add_cancel] using periodic (L n - (d : ℝ)) d
    change (↑((Real.cos (Real.pi * L n) ^ 2) ^ (K+1)) : ℂ) = _
    rw [he]
  have unit (t : ℝ) (k : ℕ) : (Real.cos t ^ 2) ^ k ≤ 1 := by
    have h : Real.cos t ^ 2 ≤ 1 := by
      linarith only [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]
    simpa only [one_pow] using pow_le_pow_left₀ (sq_nonneg (Real.cos t)) h k
  have hinterior {d n : ℕ} (hn : 2 ^ d < n) (hm : n < 2 ^ (d+1)) :
      Tendsto (fun K => dyadicBinomialPeak K n) atTop (𝓝 0) := by
    have hp : 0 < (2 : ℕ) ^ d := by positivity
    have hx : 0 < θ d n := by simpa only [hleft] using hslt d hp hn
    have hy : θ d n < Real.pi := by
      simpa only [hright] using hslt d (hp.trans hn) hm
    have hu : Real.cos (θ d n) < 1 := by
      simpa only [Real.cos_zero] using
        Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) hy.le hx
    have hb : -1 < Real.cos (θ d n) := by
      simpa only [Real.cos_pi] using
        Real.cos_lt_cos_of_nonneg_of_le_pi hx.le (le_refl Real.pi) hy
    let r := Real.cos (θ d n) ^ 2
    have hr : r < 1 := by
      dsimp only [r]
      nlinarith only [mul_pos (sub_pos.mpr hu) (show 0 < 1 + Real.cos (θ d n) by linarith)]
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ r from sq_nonneg _) hr).mul_const r
    have Hr : Tendsto (fun K : ℕ => r ^ (K+1)) atTop (𝓝 0) := by
      simpa only [pow_succ, zero_mul] using H
    rw [show (fun K => dyadicBinomialPeak K n) = (fun K : ℕ => (↑(r ^ (K+1)) : ℂ)) from
      funext (fun K => hloc K d n)]
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp Hr
  have dbl (j : ℕ) : (2 : ℕ) ^ (j+1) = 2 * 2 ^ j := by rw [pow_succ, Nat.mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K n
    rw [hloc K 0 n]
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg (Real.cos (θ 0 n))) (K+1))]
      using unit (θ 0 n) (K+1)
  · intro K j
    let D : ℕ := 2 ^ j
    let d := j+1
    have hlo : (2 : ℕ)^d = 2*D := dbl j
    have hhi : (2 : ℕ)^(d+1) = 2*(2*D) := by rw [dbl d, hlo]
    let p (x : ℝ) := ((max x 0)^2)^(K+1)
    let S (x : ℝ) := p x - p (-x)
    have hpm : Monotone p := by
      intro x y h
      exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀
        (le_max_right x 0) (max_le_max h (le_refl (0 : ℝ))) 2) (K+1)
    have hSm : Monotone S := fun _ _ h => sub_le_sub (hpm h) (hpm (neg_le_neg h))
    have hS (x : ℝ) : |S x| = (x^2)^(K+1) := by
      rcases le_total 0 x with hx | hx
      · simp [S, p, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx),
          abs_of_nonneg (pow_nonneg (sq_nonneg x) (K+1))]
      · simp [S, p, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx),
          abs_of_nonneg (pow_nonneg (sq_nonneg x) (K+1))]
    let g (n : ℕ) := S (Real.cos (θ d n))
    let v (n : ℕ) := g (2*n)
    have hg (n : ℕ) : dyadicBinomialPeak K n = (↑(|g n|) : ℂ) := by
      rw [hloc K d n]
      simp only [g, hS]
    have hanti {a b : ℕ} (ha : 2*D ≤ a) (hab : a ≤ b) (hb : b ≤ 2*(2*D)) :
        g b ≤ g a := by
      rw [← hlo] at ha
      rw [← hhi] at hb
      have hp : 0 < (2 : ℕ)^d := by positivity
      have h₀ : 0 ≤ θ d a := by simpa only [hleft] using hsle d hp ha
      have hπ : θ d b ≤ Real.pi := by
        simpa only [hright] using hsle d ((hp.trans_le ha).trans_le hab) hb
      exact hSm (Real.cos_le_cos_of_nonneg_of_le_pi h₀ hπ (hsle d (hp.trans_le ha) hab))
    have absstep (x y : ℝ) (h : y ≤ x) : | |x| - |y| | ≤ x-y := by
      apply abs_le.mpr
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
        rcases le_or_gt 0 y with hy | hy
        · rw [abs_of_nonneg hy]; constructor <;> linarith
        · rw [abs_of_neg hy]; constructor <;> linarith
      · rw [abs_of_neg hx, abs_of_neg (h.trans_lt hx)]
        constructor <;> linarith
    have step (n : ℕ) (hn : n ∈ Finset.Ico D (2*D)) :
        ‖dyadicBinomialPeak K (2*n) - dyadicBinomialPeak K (2*n+1)‖ ≤ v n - v (n+1) := by
      obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
      have ha : g (2*n+1) ≤ g (2*n) := hanti (by omega) (by omega) (by omega)
      have hb : g (2*(n+1)) ≤ g (2*n+1) := hanti (by omega) (by omega) (by omega)
      rw [hg, hg, ← Complex.ofReal_sub]
      calc
        _ = | |g (2*n)| - |g (2*n+1)| | := by simp [Real.norm_eq_abs]
        _ ≤ g (2*n) - g (2*n+1) := absstep _ _ ha
        _ ≤ _ := by dsimp only [v]; linarith only [hb]
    have tel (m : ℕ) :
        (∑ n ∈ Finset.Ico D (D+m), (v n - v (n+1))) = v D - v (D+m) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega : D ≤ D+m), ih]
        ring
    have hv (k : ℕ) : |v k| ≤ 1 := by
      dsimp only [v, g]
      rw [hS]
      exact unit _ _
    calc
      _ ≤ ∑ n ∈ Finset.Ico D (2*D), (v n - v (n+1)) := Finset.sum_le_sum step
      _ = v D - v (2*D) := by simpa only [two_mul] using tel D
      _ ≤ 2 := by linarith only [(abs_le.mp (hv D)).2, (abs_le.mp (hv (2*D))).1]
  · intro j n hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
    by_cases h : n = 2^j
    · subst n
      have H (K : ℕ) : dyadicBinomialPeak K (2*2^j) = 1 := by
        rw [← dbl j, hloc K (j+1) _, hleft]
        simp
      simpa [H] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
    · rw [if_neg h]
      apply hinterior (d := j+1)
      · rw [dbl j]; omega
      · rw [dbl (j+1), dbl j]; omega
  · intro j n hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp hn
    apply hinterior (d := j+1)
    · rw [dbl j]; omega
    · rw [dbl (j+1), dbl j]; omega
```
