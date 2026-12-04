```lean
noncomputable def logPickJet24 (a b d : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2*a, d, a+b;
     d, 2*a, d + (2/5)*(a+b);
     a+b, d + (2/5)*(a+b), 2*b / (1 - (2/5 : ℝ)^2)]

theorem logPickJet24_det (a b d : ℝ) :
    (logPickJet24 a b d).det =
      (50/21)*a*((4/25)*(a+b) - (b-a))*((4/25)*(a+b) + (b-a)) +
      (4/5)*d*((a+b)*(b-a) - (10/21)*b*d) := by
  norm_num [logPickJet24, Matrix.det_fin_three] <;> ring

theorem logPickJet24_leading_pos {a b d : ℝ}
    (ha : 227/100 ≤ a ∧ a ≤ 228/100)
    (hb : 298/100 ≤ b ∧ b ≤ 299/100)
    (hd : 0 ≤ d ∧ d ≤ 252/100) :
    0 < 2*a ∧ 0 < (2*a)^2 - d^2 ∧ 0 < (logPickJet24 a b d).det := by
  obtain ⟨hal, hau⟩ := ha
  obtain ⟨hbl, hbu⟩ := hb
  obtain ⟨hdl, hdu⟩ := hd
  have ha0 : 0 < a := by linarith
  have hm : 0 < (4/25)*(a+b) - (b-a) := by linarith
  have hp : 0 < (4/25)*(a+b) + (b-a) := by linarith
  have h₁ := mul_le_mul (show (21/4 : ℝ) ≤ a+b by linarith)
    (show (7/10 : ℝ) ≤ b-a by linarith) (by norm_num : (0 : ℝ) ≤ 7/10)
    (show 0 ≤ a+b by linarith)
  have h₂ := mul_le_mul (show b ≤ 3 by linarith) hdu hdl (by norm_num : (0 : ℝ) ≤ 3)
  have hq : 0 ≤ (a+b)*(b-a) - (10/21)*b*d := by linarith only [h₁, h₂]
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith only [mul_pos (show 0 < 2*a-d by linarith) (show 0 < 2*a+d by linarith)]
  · rw [logPickJet24_det]
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
```
