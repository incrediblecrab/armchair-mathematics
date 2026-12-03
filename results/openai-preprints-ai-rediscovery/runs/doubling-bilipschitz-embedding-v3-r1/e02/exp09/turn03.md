```lean
namespace Annular

def hat (j t : ℝ) : ℝ := max 0 (1 - |t-j|)

theorem hat_nonneg (j t : ℝ) : 0 ≤ hat j t := le_max_left ..

theorem hat_le_one (j t : ℝ) : hat j t ≤ 1 :=
  max_le (by norm_num) (by linarith [abs_nonneg (t-j)])

theorem hat_lip (j s t : ℝ) : |hat j s - hat j t| ≤ |s-t| := by
  have h₁ := abs_add_le (s-t) (t-j)
  have h₂ := abs_add_le (t-s) (s-j)
  rw [show s-t+(t-j) = s-j by ring] at h₁
  rw [show t-s+(s-j) = t-j by ring, abs_sub_comm t s] at h₂
  unfold hat
  rw [abs_le]
  simp only [max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (s-t)]

def ix (c : Fin 3) (n : ℤ) : ℤ := 3*n + c.val

noncomputable def pick (c : Fin 3) (t : ℝ) : ℤ :=
  ⌊(t - c.val + 1)/3⌋

theorem pick_unique (c : Fin 3) (t : ℝ) (n : ℤ)
    (h : |t - (ix c n : ℝ)| < 1) : pick c t = n := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  unfold ix at hl hu
  push_cast at hl hu
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith

noncomputable def weight (c : Fin 3) (t : ℝ) : ℝ :=
  hat (ix c (pick c t)) t

theorem heavy (t : ℝ) : ∃ c : Fin 3, 1/2 ≤ weight c t := by
  let j : ℤ := ⌊t + 1/2⌋
  let c : Fin 3 := ⟨(j % 3).toNat, by omega⟩
  have hi : ix c (j / 3) = j := by dsimp [ix,c]; omega
  have hl : (j : ℝ) ≤ t + 1/2 := Int.floor_le _
  have hu : t + 1/2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have h : |t - (j : ℝ)| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hp : pick c t = j / 3 := pick_unique c t _ (by rw [hi]; linarith)
  refine ⟨c, ?_⟩
  unfold weight
  rw [hp,hi]
  exact le_trans (by linarith : 1/2 ≤ 1 - |t - (j : ℝ)|) (le_max_right ..)

theorem off (c : Fin 3) (t : ℝ) (n : ℤ) (h : pick c t ≠ n) :
    hat (ix c n) t = 0 := by
  apply le_antisymm _ (hat_nonneg ..)
  apply max_le le_rfl
  by_contra! hp
  exact h (pick_unique c t n (by linarith))

theorem switch (c : Fin 3) (s t : ℝ) (hne : pick c s ≠ pick c t) :
    weight c s + weight c t ≤ |s-t| := by
  let i : ℝ := ix c (pick c s)
  let j : ℝ := ix c (pick c t)
  have gapZ : (2 : ℤ) ≤ |ix c (pick c s) - ix c (pick c t)| := by
    unfold ix
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  have gap : 2 ≤ |i-j| := by dsimp [i,j]; exact_mod_cast gapZ
  have h₁ := abs_add_le (i-s) (s-t)
  have h₂ := abs_add_le (i-t) (t-j)
  rw [show i-s+(s-t) = i-t by ring, abs_sub_comm i s] at h₁
  rw [show i-t+(t-j) = i-j by ring] at h₂
  have a : hat i t = 0 := off c t _ (Ne.symm hne)
  have b : hat j s = 0 := off c s _ hne
  have l := hat_lip i s t
  have r := hat_lip j s t
  rw [a, sub_zero, abs_of_nonneg (hat_nonneg ..)] at l
  rw [b, zero_sub, abs_neg, abs_of_nonneg (hat_nonneg ..)] at r
  change hat i s + hat j t ≤ |s-t|
  rcases le_or_gt (1 - |s-i|) 0 with hs | hs
  · rw [show hat i s = 0 from max_eq_left hs, zero_add]
    exact r
  rcases le_or_gt (1 - |t-j|) 0 with ht | ht
  · rw [show hat j t = 0 from max_eq_left ht, add_zero]
    exact l
  rw [show hat i s = 1 - |s-i| from max_eq_right hs.le,
      show hat j t = 1 - |t-j| from max_eq_right ht.le]
  linarith

noncomputable def block {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Fin 3) (s : ℝ) (u : ℤ → E) : E :=
  weight c s • u (ix c (pick c s))

theorem block_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Fin 3) (u v : ℤ → E) (s t r R d : ℝ)
    (hr : 0 ≤ r) (hrR : r ≤ R) (hrad : R-r ≤ d)
    (hlog : r * |s-t| ≤ 2*(R-r))
    (hu : ∀ n, ‖u n‖ ≤ R) (hv : ∀ n, ‖v n‖ ≤ r)
    (hd : ∀ n, dist (u n) (v n) ≤ d) :
    dist (block c s u) (block c t v) ≤ 3*d := by
  let i := ix c (pick c s)
  let j := ix c (pick c t)
  let w := weight c s
  let z := weight c t
  have hw : 0 ≤ w := hat_nonneg ..
  have hz : 0 ≤ z := hat_nonneg ..
  have hw' : w ≤ 1 := hat_le_one ..
  change dist (w • u i) (z • v j) ≤ 3*d
  by_cases he : pick c s = pick c t
  · have hij : i = j := congrArg (ix c) he
    rw [← hij]
    have hdiff : |w-z| ≤ |s-t| := by
      change |hat (i : ℝ) s - hat (j : ℝ) t| ≤ _
      rw [← hij]
      exact hat_lip .. 
    have e₁ : dist (w • u i) (w • v i) = w * dist (u i) (v i) := by
      simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
    have e₂ : dist (w • v i) (z • v i) = |w-z| * ‖v i‖ := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have tri := dist_triangle (w • u i) (w • v i) (z • v i)
    rw [e₁,e₂] at tri
    have e := mul_le_mul hdiff (hv i) (norm_nonneg _) (abs_nonneg _)
    have f := mul_le_mul_of_nonneg_right hw' (dist_nonneg (x := u i) (y := v i))
    linarith [hd i]
  · have tri := dist_triangle (w • u i) 0 (z • v j)
    simp only [dist_zero_right, dist_zero_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hw, abs_of_nonneg hz] at tri
    have e₁ := mul_le_mul_of_nonneg_left (hu i) hw
    have e₂ := mul_le_mul_of_nonneg_left (hv j) hz
    have e₃ := mul_le_mul_of_nonneg_right hw' (sub_nonneg.mpr hrR)
    have e₄ : r*(w+z) ≤ r*|s-t| := mul_le_mul_of_nonneg_left (switch c s t he) hr
    linarith

end Annular
```
