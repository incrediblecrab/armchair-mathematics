```lean
def whitneyLens (R s u v : ℝ) : Prop :=
  u^2 + v^2 ≤ s^2 ∧ ((R - 1) - u)^2 + v^2 ≤ (R - s)^2

theorem whitney_individual (R s p : ℝ) (hs : s = p^2)
    (h1 : 1 ≤ s) (hR : 2*s ≤ R) :
    whitneyLens R s (s - 1/2) (p/2) := by
  constructor <;> nlinarith

theorem whitney_axis_le {a b v : ℝ} (hb : 0 ≤ b)
    (hf : a^2 + v^2 ≤ b^2) : a ≤ b := by
  by_contra! h
  have H := mul_pos (sub_pos.mpr h) (show 0 < a + b by linarith)
  nlinarith only [H, hf, sq_nonneg v]

theorem whitney_guards {R s p u v : ℝ} (hp : 0 ≤ p) (hs : s = p^2)
    (hR : s ≤ R) (hf : whitneyLens R s u v) :
    0 ≤ s - u ∧ s - u ≤ 1 ∧ v ≤ 2*p := by
  have h0 : 0 ≤ s := hs ▸ sq_nonneg p
  have ha := whitney_axis_le h0 hf.1
  have hb := whitney_axis_le (sub_nonneg.mpr hR) hf.2
  have hc : 0 ≤ 1 - (s-u) := by linarith
  refine ⟨by linarith, by linarith, ?_⟩
  apply whitney_axis_le (v := 0) (by linarith)
  nlinarith only [hf.1, hs, mul_nonneg h0 hc, sq_nonneg (s-u), h0]

theorem whitney_lag_step (p u v U V : ℝ) (hp : 0 < p)
    (hprev : v ≤ 2*p) (hnext : 16*p/4 ≤ V)
    (hd : (U-u)^2 + (V-v)^2 ≤ (255*p^2)^2) :
    1/128 ≤ 255*p^2 - (U-u) := by
  have hV : 2*p ≤ V-v := by linarith
  have hSq := pow_le_pow_left₀ (show 0 ≤ 2*p by linarith) hV 2
  have hEnergy : 4*p^2 ≤ 2*(255*p^2)*(255*p^2-(U-u)) := by
    nlinarith only [hSq, hd, sq_nonneg (255*p^2-(U-u))]
  by_contra! hl
  have hBad := mul_pos (show 0 < p^2 by positivity) (sub_pos.mpr hl)
  nlinarith only [hBad, hEnergy, sq_nonneg p]
```
