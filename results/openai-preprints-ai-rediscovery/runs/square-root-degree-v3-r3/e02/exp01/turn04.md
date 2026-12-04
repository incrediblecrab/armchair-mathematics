```lean
noncomputable section

def hlNewton {k : ℕ} (a : Fin k → ℝ) (t : Fin 9) : ℝ :=
  ∑ j, (t.val.choose j.val : ℝ) * a j

def hlMean8 (v : Fin 9 → ℝ) : ℝ :=
  (∑ t, (Nat.choose 8 t.val : ℝ) * v t) / 256

def hlHull (m h p : ℝ) : Prop :=
  ∀ e d : Bool,
    sign e * h + sign d * (m + p) ≤ 2 ∧
    sign e * h + sign d * (3 * m - p) ≤ 6

theorem hlHull_heavy {m h p : ℝ} (hf : hlHull m h p) : h ≤ 2 := by
  have hp := (hf false false).1
  have hn := (hf false true).1
  norm_num [sign] at hp hn
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem hl_shell_dual (a : Fin 6 → ℝ) (b : Fin 4 → ℝ) (c : Fin 2 → ℝ)
    (hf : ∀ t, hlHull (hlNewton a t) (hlNewton b t) (hlNewton c t)) :
    (3 / 2 : ℝ) * (hlMean8 (hlNewton b) / 2) +
      hlMean8 (fun t => (8 - 2 * (t.val : ℝ)) * hlNewton a t) / 2 ≤ 33 / 14 := by
  have e0 := (hf 0 true false).2
  have e1 := (hf 1 false false).2
  have e2 := (hf 2 false false).2
  have e3 := (hf 3 false false).1
  have e4 := hlHull_heavy (hf 4)
  have e5 := (hf 5 false true).1
  have e6 := (hf 6 false true).2
  have e7 := (hf 7 false true).2
  have e8 := (hf 8 true true).2
  norm_num [hlMean8, hlNewton, Fin.sum_univ_succ, Nat.choose, sign] at
    e0 e1 e2 e3 e4 e5 e6 e7 e8 ⊢
  linarith only [e0, e1, e2, e3, e4, e5, e6, e7, e8]

theorem hl_cutoff {A B : ℝ} (ha₀ : 0 ≤ A) (ha₁ : A ≤ 1)
    (hd : (3 / 2 : ℝ) * A + B ≤ 33 / 14) :
    A * Real.sqrt (1 + Real.sqrt 2) + B < 1 + Real.sqrt 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hu : Real.sqrt 2 ≤ 115 / 81 := by
    nlinarith [sq_nonneg (Real.sqrt 2 - 115 / 81)]
  have hr : Real.sqrt (1 + Real.sqrt 2) ≤ 14 / 9 := by
    have h := Real.sq_sqrt (show 0 ≤ 1 + Real.sqrt 2 by positivity)
    nlinarith [sq_nonneg (Real.sqrt (1 + Real.sqrt 2) - 14 / 9)]
  have hl : (89 / 63 : ℝ) < Real.sqrt 2 := by
    by_contra! hn
    have h := mul_self_le_mul_self (Real.sqrt_nonneg 2) hn
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hr ha₀]

end
```
