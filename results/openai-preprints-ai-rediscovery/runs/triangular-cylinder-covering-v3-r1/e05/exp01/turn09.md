```lean
-- Reserve a vertical margin d around a disk spanning every profitable time.
-- P is the largest absolute short-coordinate speed; d bounds both widths.
theorem twoFoot_disk_aperture {P d t₀ t₁ : ℝ} (hP : 0 ≤ P) (hd : 0 ≤ d)
    (hbudget : 24*d*max 1 (P+1/2) ≤ 1)
    (h₀ : -1 ≤ t₀) (h₁ : t₁ ≤ d/2)
    (hsweep : P*(t₁-t₀) ≤ (1+t₀)/2 + (1+t₁)/2 + d) :
    Real.sqrt (1/2+P^2)*(t₁-t₀) + d ≤ 1-t₁ := by
  let M := max 1 (P+1/2)
  let A := Real.sqrt (1/2+P^2)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have gap : A ≤ M-1/8 := by
    change Real.sqrt _ ≤ max 1 (P+1/2)-1/8
    by_cases h : P ≤ 1/2
    · rw [max_eq_left (show P+1/2 ≤ 1 by linarith), Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      nlinarith only [mul_nonneg (show 0 ≤ 1/2-P by linarith)
        (show 0 ≤ 1/2+P by linarith)]
    · rw [max_eq_right (show 1 ≤ P+1/2 by linarith), Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith only [lt_of_not_ge h]⟩
  have hL : M*(t₁-t₀) ≤ 1+3*d/2 := by
    dsimp only [M]
    rcases le_total 1 (P+1/2) with h | h
    · rw [max_eq_right h]
      nlinarith only [hsweep,h₁]
    · rw [max_eq_left h,one_mul]
      linarith only [h₀,h₁,hd]
  change 24*d*M ≤ 1 at hbudget
  change A*(t₁-t₀)+d ≤ 1-t₁
  apply (mul_le_mul_iff_right₀ hM).mp
  calc
    M*(A*(t₁-t₀)+d) = A*(M*(t₁-t₀))+M*d := by ring
    _ ≤ A*(1+3*d/2)+M*d :=
      add_le_add_left (mul_le_mul_of_nonneg_left hL hA) _
    _ ≤ M*(1-t₁) := by
      nlinarith only [gap, hbudget,
        mul_le_mul_of_nonneg_right (show A ≤ M by linarith only [gap]) hd,
        mul_le_mul_of_nonneg_left h₁ hM.le]

-- The disk is the projection of uniform sphere area in (A*t,y,z).
-- Its t marginal is uniform on [t₀,t₁]. Independent uniform vertical
-- translation over width w bounds each conditional y density by 1/w.
-- Any y-strip of trace height h and speed q costs at most h/sqrt(A²+q²)
-- in time units, even after the vertical translation.
theorem twoFoot_disk_price {p q P w W h : ℝ} (hp : |p| ≤ P)
    (hw : 0 ≤ w) (hW : w ≤ W) (hh : 0 ≤ h) :
    w*h / Real.sqrt ((Real.sqrt (1/2+P^2))^2+q^2) ≤
      W*h / Real.sqrt (1/2+p^2+q^2) := by
  rw [Real.sq_sqrt (by positivity)]
  have hs : p^2 ≤ P^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg p) hp 2
  exact div_le_div₀ (mul_nonneg (hw.trans hW) hh)
    (mul_le_mul_of_nonneg_right hW hh) (by positivity)
    (Real.sqrt_le_sqrt (by linarith only [hs]))
```
