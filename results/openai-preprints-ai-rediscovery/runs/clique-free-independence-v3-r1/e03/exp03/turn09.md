```lean
namespace LinkWindow

private theorem soften {L μ h : ℝ} (hh : 0 ≤ h)
    (ent : ∀ x : ℝ, L ≤ μ*x + h*Real.log (1 + Real.exp (-x))) (x : ℝ) :
    L ≤ μ*x + h*Real.exp (-x) := by
  have he : 1 + Real.exp (-x) ≤ Real.exp (Real.exp (-x)) := by
    linarith [Real.add_one_le_exp (Real.exp (-x))]
  have hl := Real.log_le_log (show 0 < 1 + Real.exp (-x) by positivity) he
  rw [Real.log_exp] at hl
  linarith only [ent x, mul_le_mul_of_nonneg_left hl hh]

theorem marked_size {L μ h M ε : ℝ} (hL : 0 < L) (hh : 0 ≤ h)
    (hM : 0 < M) (hμ : μ ≤ M) (hε : ε ≤ 1)
    (ent : ∀ x : ℝ, L ≤ μ*x + h*Real.log (1 + Real.exp (-x))) :
    ε * L * Real.exp ((1-ε)*L/M) ≤ h := by
  let x := (1-ε)*L/M
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (sub_nonneg.mpr hε) hL.le) hM.le
  have hMx : M*x = (1-ε)*L := by dsimp [x]; field_simp
  have hmx := mul_le_mul_of_nonneg_right hμ hx
  rw [hMx] at hmx
  have hb := soften hh ent x
  have hc : ε*L ≤ h*Real.exp (-x) := by linarith
  have hd := mul_le_mul_of_nonneg_right hc (Real.exp_pos x).le
  simpa [Real.exp_neg, mul_assoc, (Real.exp_pos x).ne', x] using hd

theorem scored_link {D t Z μ h α : ℝ}
    (ht : 0 < t) (hZ : 1 < Z) (hh : 0 ≤ h) (hμ : 0 ≤ μ) (hD : μ ≤ D)
    (score : D + Z*μ ≤ t*(1+Z))
    (ind : α * Real.log 2 ≤ Real.log Z)
    (ent : ∀ x : ℝ, Real.log Z ≤ μ*x + h*Real.log (1 + Real.exp (-x))) :
    D/t-1 ≤ Z ∧ μ ≤ t ∧
      α * Real.log 2 * Real.exp (Real.log Z / (2*t)) ≤ 2*h := by
  have hz : 0 ≤ Z := by linarith
  have hd : D ≤ (1+Z)*t := by nlinarith only [score, mul_nonneg hz hμ]
  have hm : μ ≤ t := by
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn) (show 0 < 1+Z by linarith)
    nlinarith only [hp, hD, score]
  refine ⟨by linarith only [(div_le_iff₀ ht).mpr hd], hm, ?_⟩
  have hs := marked_size (Real.log_pos hZ) hh ht hm
    (by norm_num : (1/2 : ℝ) ≤ 1) ent
  have he : (1 - (1/2 : ℝ))*Real.log Z/t = Real.log Z/(2*t) := by
    field_simp <;> ring
  rw [he] at hs
  have hi := mul_le_mul_of_nonneg_right ind (Real.exp_pos (Real.log Z/(2*t))).le
  nlinarith only [hi, hs]

theorem ramsey_entropy_cost {L μ h C ε : ℝ} (p : ℕ)
    (hL : 0 < L) (hh : 0 ≤ h) (hC : 0 < C) (hε : 0 < ε)
    (cap : h ≤ C * L^(p+1))
    (ent : ∀ x : ℝ, L ≤ μ*x + h*Real.log (1 + Real.exp (-x))) :
    (1-ε)*L ≤ μ*((p : ℝ)*Real.log L + Real.log (C/ε)) := by
  let a := (C/ε)*L^p
  have ha : 0 < a := mul_pos (div_pos hC hε) (pow_pos hL p)
  have he : Real.exp (-Real.log a) = a⁻¹ := by rw [Real.exp_neg, Real.exp_log ha]
  have hc : h*a⁻¹ ≤ ε*L := by
    rw [← div_eq_mul_inv, div_le_iff₀ ha]
    calc
      h ≤ C * L^(p+1) := cap
      _ = ε*L*a := by dsimp [a]; rw [pow_succ]; field_simp <;> ring
  have hb := soften hh ent (Real.log a)
  rw [he] at hb
  have hx : Real.log a = (p : ℝ)*Real.log L + Real.log (C/ε) := by
    dsimp [a]
    rw [Real.log_mul (div_pos hC hε).ne' (pow_pos hL p).ne', Real.log_pow, add_comm]
  rw [hx] at hb
  linarith

theorem ramsey_entropy_window {L μ h C M : ℝ} (p : ℕ)
    (hL : 0 < L) (hh : 0 ≤ h) (hC : 0 < C)
    (hM : 0 < M) (hμ : 0 ≤ μ) (hm : μ ≤ M)
    (cap : h ≤ C * L^(p+1))
    (ent : ∀ x : ℝ, L ≤ μ*x + h*Real.log (1 + Real.exp (-x))) :
    L ≤ 4*M*((p : ℝ)*Real.log (4*((p : ℝ)+1)*M) + Real.log (2*C)) := by
  have hb := ramsey_entropy_cost p hL hh hC (by norm_num : (0 : ℝ) < 1/2) cap ent
  have h2 : C/(1/2) = 2*C := by ring
  rw [h2] at hb
  have hu : 0 ≤ (p : ℝ)*Real.log L + Real.log (2*C) := by
    by_contra! hn
    have he := mul_nonpos_of_nonneg_of_nonpos hμ hn.le
    linarith only [hb, he, hL]
  have hc := hb.trans (mul_le_mul_of_nonneg_right hm hu)
  let A := 4*((p : ℝ)+1)*M
  have hA : 0 < A := by dsimp [A]; positivity
  have hl : Real.log L ≤ Real.log A + L/A := by
    have he := Real.add_one_le_exp (Real.log (L/A))
    rw [Real.exp_log (div_pos hL hA), Real.log_div hL.ne' hA.ne'] at he
    linarith
  have hw := mul_le_mul_of_nonneg_left hl (show 0 ≤ M*(p : ℝ) by positivity)
  have hr : M*(p : ℝ)*(L/A) ≤ L/4 := by
    rw [← mul_div_assoc, div_le_iff₀ hA]
    dsimp [A]
    nlinarith only [mul_nonneg hL.le hM.le]
  change L ≤ 4*M*((p : ℝ)*Real.log A + Real.log (2*C))
  nlinarith only [hc, hw, hr]

end LinkWindow
```
