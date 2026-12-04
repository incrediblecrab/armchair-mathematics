```lean
namespace CubicRepair
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def poly (A B C D : E) (x : ℝ) : E :=
  A + x • B + x^2 • C + x^3 • D

theorem chord_identity (A B C D : E) (s : ℝ) :
    (6*s) • (poly A B C D 1 - poly A B C D (-1)) =
      (1-s^2) • (poly A B C D (-1+s) - poly A B C D (-1-s)) +
      (4+2*s^2) • (poly A B C D s - poly A B C D (-s)) +
      (1-s^2) • (poly A B C D (1+s) - poly A B C D (1-s)) := by
  unfold poly
  module

theorem chord_bound (A B C D : E) {s T : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (h₁ : ‖poly A B C D (-1+s) - poly A B C D (-1-s)‖ ≤ 4*s^2*T)
    (h₂ : ‖poly A B C D s - poly A B C D (-s)‖ ≤ 4*s^2*T)
    (h₃ : ‖poly A B C D (1+s) - poly A B C D (1-s)‖ ≤ 4*s^2*T) :
    ‖poly A B C D 1 - poly A B C D (-1)‖ ≤ 4*s*T := by
  have hc : 0 ≤ 1-s^2 := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs')]
  have he := congrArg norm (chord_identity A B C D s)
  have tri (x y z : E) : ‖x+y+z‖ ≤ ‖x‖+‖y‖+‖z‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le x y) (le_refl ‖z‖))
  have hh := he.le.trans (tri _ _ _)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc,
    abs_of_nonneg (by positivity : 0 ≤ 4+2*s^2),
    abs_of_nonneg (by positivity : 0 ≤ 6*s)] at hh
  have H := hh.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left h₁ hc)
      (mul_le_mul_of_nonneg_left h₂ (by positivity)))
    (mul_le_mul_of_nonneg_left h₃ hc))
  apply le_of_mul_le_mul_left (a := 6*s) _ (by positivity)
  calc
    _ ≤ _ := H
    _ = _ := by ring

def digit (i : Fin 3) : ℝ := (i.val : ℝ) - 1
def u (s : ℝ) (i : Fin 3 × Fin 3) : ℝ := digit i.1 + s * digit i.2
def h (s : ℝ) (i : Fin 3 × Fin 3) : ℝ := (digit i.1 + s^2 * digit i.2) / 4

theorem digit_gap (i j : Fin 3) :
    digit i - digit j = 0 ∨ (1 ≤ |digit i - digit j| ∧ |digit i - digit j| ≤ 2) := by
  fin_cases i <;> fin_cases j <;> norm_num [digit]

theorem chart_est {s a b : ℝ} (hs : 0 < s) (hs' : s ≤ 1/8)
    (ha : a = 0 ∨ (1 ≤ |a| ∧ |a| ≤ 2))
    (hb : b = 0 ∨ (1 ≤ |b| ∧ |b| ≤ 2)) :
    |a+s^2*b|/4 ≤ (a+s*b)^2 ∧ (a+s*b)^2 ≤ 32*(|a+s^2*b|/4) := by
  rcases ha with rfl | ⟨hal, hau⟩
  · rcases hb with rfl | ⟨hbl, hbu⟩
    · norm_num
    · simp only [zero_add, abs_mul, abs_of_nonneg (sq_nonneg s), mul_pow]
      have h₁ := mul_le_mul_of_nonneg_left hbl (abs_nonneg b)
      have h₂ := mul_le_mul_of_nonneg_left hbu (abs_nonneg b)
      rw [← sq, sq_abs] at h₁ h₂
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg s),
        mul_le_mul_of_nonneg_left h₂ (sq_nonneg s), mul_nonneg (sq_nonneg s) (abs_nonneg b)]
  · have hb' : |b| ≤ 2 := hb.elim (fun e => by simp [e]) And.right
    have est (v : ℝ) : |a| - |v| ≤ |a+v| ∧ |a+v| ≤ |a|+|v| := by
      have z := abs_add_le (a+v) (-v)
      simp only [add_neg_cancel_right, abs_neg] at z
      exact ⟨by linarith, abs_add_le _ _⟩
    have t := est (s*b)
    have w := est (s^2*b)
    rw [abs_mul, abs_of_pos hs] at t
    rw [abs_mul, abs_of_nonneg (sq_nonneg s)] at w
    have sb := mul_le_mul hs' hb' (abs_nonneg b) (by norm_num)
    have sb' := mul_le_mul (pow_le_pow_left₀ hs.le hs' 2) hb' (abs_nonneg b) (by norm_num)
    have lo : 3/4 ≤ |a+s*b| := by linarith [t.1]
    have hi : |a+s*b| ≤ 9/4 := by linarith [t.2]
    have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4) lo 2
    have r := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs] at l r
    constructor <;> linarith [w.1, w.2]

theorem chart_promise {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/8) (i j : Fin 3 × Fin 3) :
    dist (h s i) (h s j) ≤ dist (u s i) (u s j)^2 ∧
    dist (u s i) (u s j)^2 ≤ 32 * dist (h s i) (h s j) := by
  have H := chart_est hs hs' (digit_gap i.1 j.1) (digit_gap i.2 j.2)
  have p : u s i - u s j = digit i.1 - digit j.1 + s*(digit i.2 - digit j.2) := by
    unfold u
    ring
  have q : h s i - h s j = (digit i.1 - digit j.1 + s^2*(digit i.2 - digit j.2))/4 := by
    unfold h
    ring
  simpa only [Real.dist_eq, sq_abs, p, q, abs_div, abs_of_pos (by norm_num : (0:ℝ)<4)]
    using H

theorem cubic_lower_bound (A B C W : E) {s a T : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1/8) (ha : 0 < a)
    (hf : ∀ i j : Fin 3 × Fin 3,
      a * dist (h s i) (h s j) ≤ dist (poly A B C W (u s i)) (poly A B C W (u s j)) ∧
      dist (poly A B C W (u s i)) (poly A B C W (u s j)) ≤ T*a*dist (h s i) (h s j)) :
    1 ≤ s*T := by
  have near (j : Fin 3) :
      ‖poly A B C W (digit j+s) - poly A B C W (digit j-s)‖ ≤
        4*s^2*(T*a/8) := by
    have e : dist (h s (j,2)) (h s (j,0)) = s^2/2 := by
      rw [Real.dist_eq, show h s (j,2) - h s (j,0) = s^2/2 by
        norm_num [h, digit] <;> ring]
      exact abs_of_nonneg (by positivity)
    have H := (hf (j,2) (j,0)).2
    rw [e, dist_eq_norm,
      show u s (j,2) = digit j+s by norm_num [u,digit],
      show u s (j,0) = digit j-s by norm_num [u,digit] <;> ring] at H
    exact H.trans_eq (by ring)
  have H := chord_bound A B C W (s := s) (T := T*a/8) hs (by linarith)
    (by simpa only [show digit 0 = -1 by norm_num [digit]] using near 0)
    (by simpa only [show digit 1 = 0 by norm_num [digit], zero_add, zero_sub] using near 1)
    (by simpa only [show digit 2 = 1 by norm_num [digit]] using near 2)
  have F := (hf (2,1) (0,1)).1
  rw [show dist (h s (2,1)) (h s (0,1)) = 1/2 by norm_num [h,digit,Real.dist_eq],
    dist_eq_norm, show u s (2,1) = 1 by norm_num [u,digit],
    show u s (0,1) = -1 by norm_num [u,digit]] at F
  apply le_of_mul_le_mul_left (a := a) _ ha
  nlinarith only [F, H]

end
end CubicRepair
```
