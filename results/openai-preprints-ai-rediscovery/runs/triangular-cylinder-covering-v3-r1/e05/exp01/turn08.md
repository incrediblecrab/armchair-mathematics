```lean
-- If the short-side overlap is at most w, a saving can only occur
-- inside this time window. Either individual footprint area pays the
-- entire window when the other height is H and w+W+H ≤ 1.
theorem twoFoot_window_bound {w W h H : ℝ} (hw : 0 ≤ w) (hW : w ≤ W)
    (hcap : w + W + H ≤ 1) (g : ℝ → ENNReal)
    (hg : ∀ t, g t ≤ ENNReal.ofReal w)
    (hs : ∀ t, g t ≠ 0 → 1-(h+H+w) ≤ t ∧ t ≤ w/2) :
    (∫⁻ t, g t) ≤ ENNReal.ofReal (w*h) := by
  let I := Icc (1-(h+H+w)) (w/2)
  calc
    _ ≤ ∫⁻ t : ℝ, I.indicator (fun _ => ENNReal.ofReal w) t := by
      apply lintegral_mono
      intro t
      by_cases ht : t ∈ I
      · simpa only [Set.indicator_of_mem ht] using hg t
      · have hz : g t = 0 := by
          by_contra hn
          exact ht (hs t hn)
        simp [hz]
    _ = ENNReal.ofReal (w * (w/2-(1-(h+H+w)))) := by
      dsimp only [I]
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
        ENNReal.ofReal_mul hw]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hw)

-- Exhaustive velocity alternatives for the thin-footprint exclusion.
-- The four alternatives respectively use the first window price, the
-- second window price, relative short-side drift, or a common diagonal.
theorem twoFoot_capped_speed_cases (p q r s : ℝ)
    (hq : |q| ≤ 1/2) (hs : |s| ≤ 1/2) :
    let v := fun x y : ℝ => Real.sqrt (1/2 + x^2 + y^2)
    v p q ≤ 1 ∨ v r s ≤ 1 ∨
      (v p q ≤ |p-r| ∧ v r s ≤ |p-r|) ∨
      ∃ e ∈ ({-1,1} : Set ℝ),
        v p q ≤ |1+e*p-q| ∧ v r s ≤ |1+e*r-s| := by
  dsimp only
  have cap (y : ℝ) (hy : |y| ≤ 1/2) : y^2 ≤ 1/4 := by
    obtain ⟨hl,hu⟩ := abs_le.mp hy
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have slow (x y : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
      Real.sqrt (1/2+x^2+y^2) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith only [cap x hx, cap y hy]⟩
  have fast (x y : ℝ) (hx : 1/2 ≤ |x|) (hy : |y| ≤ 1/2) :
      Real.sqrt (1/2+x^2+y^2) ≤ |x|+1/2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [sq_abs x, cap y hy, hx]⟩
  have diag (x y : ℝ) (hx : 1/2 ≤ x) (hy : |y| ≤ 1/2) :
      Real.sqrt (1/2+x^2+y^2) ≤ |1+x-y| := by
    rw [Real.sqrt_le_iff, sq_abs]
    obtain ⟨_,hu⟩ := abs_le.mp hy
    have H := mul_le_mul (show (3:ℝ)/2 ≤ 1+x by linarith)
      (show (1:ℝ)/2 ≤ 1-y by linarith) (by norm_num) (by linarith)
    exact ⟨abs_nonneg _, by linarith only [H]⟩
  by_cases hp : |p| ≤ 1/2
  · exact Or.inl (slow p q hp hq)
  by_cases hr : |r| ≤ 1/2
  · exact Or.inr (Or.inl (slow r s hr hs))
  right; right
  have fp := fast p q (le_of_not_ge hp) hq
  have fr := fast r s (le_of_not_ge hr) hs
  by_cases P : 0 ≤ p <;> by_cases R : 0 ≤ r
  · right
    rw [abs_of_nonneg P] at hp
    rw [abs_of_nonneg R] at hr
    exact ⟨1, by simp, by simpa using diag p q (le_of_not_ge hp) hq,
      by simpa using diag r s (le_of_not_ge hr) hs⟩
  · left
    rw [abs_of_nonneg P] at fp hp
    rw [abs_of_neg (lt_of_not_ge R)] at fr hr
    rw [abs_of_nonneg (show 0 ≤ p-r by linarith)]
    exact ⟨by linarith, by linarith⟩
  · left
    rw [abs_of_neg (lt_of_not_ge P)] at fp hp
    rw [abs_of_nonneg R] at fr hr
    rw [abs_of_nonpos (show p-r ≤ 0 by linarith)]
    exact ⟨by linarith, by linarith⟩
  · right
    rw [abs_of_neg (lt_of_not_ge P)] at hp
    rw [abs_of_neg (lt_of_not_ge R)] at hr
    exact ⟨-1, by simp, by simpa using diag (-p) q (le_of_not_ge hp) hq,
      by simpa using diag (-r) s (le_of_not_ge hr) hs⟩
```
