```lean
namespace LinkWindow

private theorem soften {L μ h : ℝ} (hh : 0 ≤ h)
    (ent : ∀ x : ℝ, L ≤ μ*x + h*Real.log (1 + Real.exp (-x))) (x : ℝ) :
    L ≤ μ*x + h*Real.exp (-x) := by
  have he : 1 + Real.exp (-x) ≤ Real.exp (Real.exp (-x)) := by
    linarith [Real.add_one_le_exp (Real.exp (-x))]
  have hl := Real.log_le_log (show 0 < 1 + Real.exp (-x) by positivity) he
  rw [Real.log_exp] at hl
  exact (ent x).trans (add_le_add_left (mul_le_mul_of_nonneg_left hl hh) _)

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
      _ = ε*L*a := by dsimp [a]; rw [pow_succ]; field_simp; ring
  have hb := soften hh ent (Real.log a)
  rw [he] at hb
  have hx : Real.log a = (p : ℝ)*Real.log L + Real.log (C/ε) := by
    dsimp [a]
    rw [Real.log_mul (div_pos hC hε).ne' (pow_pos hL p).ne', Real.log_pow, add_comm]
  rw [hx] at hb
  linarith

end LinkWindow
```
