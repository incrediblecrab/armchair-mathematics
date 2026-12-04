```lean
-- For an arbitrary plane normal, sort its values on the four vertices.
-- Write A,B,C for the successive gaps, and t for height above vertex 2.
-- The two outside sections are triangular; the middle section is the
-- difference of two similar triangles. These are their raw section
-- densities (section area divided by the length of the normal).
-- Optimizing over translates gives exactly 1/(2*(A+2*B+C)).
noncomputable def fourAxisSection (A B C t : ℝ) : ℝ :=
  if t < 0 then (A+t)^2 / (2*A*(A+B)*(A+B+C))
  else if B < t then (B+C-t)^2 / (2*C*(B+C)*(A+B+C))
  else (A+t)^2 / (2*A*(A+B)*(A+B+C)) - t^2 / (2*A*B*(B+C))

theorem fourAxisSection_max (A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    IsGreatest (fourAxisSection A B C '' Icc (-A) (B+C))
      (1 / (2*(A+2*B+C))) := by
  let D := A+2*B+C
  let W := 2*(A+B)*(A+B+C)*B*(B+C)
  let mid := fun t : ℝ =>
    (A+t)^2 / (2*A*(A+B)*(A+B+C)) - t^2 / (2*A*B*(B+C))
  have hD : 0 < D := by dsimp [D]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hab : 0 < A+B := by positivity
  have hbc : 0 < B+C := by positivity
  have habc : 0 < A+B+C := by positivity
  have gap (t : ℝ) : mid t =
      1/(2*D) - (D*t-B*(B+C))^2/(D*W) := by
    dsimp only [mid]
    field_simp [hD.ne',hW.ne',hA.ne',hB.ne',hab.ne',hbc.ne',habc.ne']
    dsimp only [D,W]
    ring
  have bound (t : ℝ) : mid t ≤ 1/(2*D) := by
    rw [gap]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (mul_pos hD hW).le)
  let k := B*(B+C)/D
  have hk : 0 < k := div_pos (mul_pos hB hbc) hD
  have hkB : k ≤ B := by
    apply (div_le_iff₀ hD).mpr
    dsimp only [D]
    nlinarith only [mul_nonneg hB.le hab.le]
  have he : D*k = B*(B+C) := by
    rw [mul_comm D k]
    exact div_mul_cancel₀ _ hD.ne'
  constructor
  · refine ⟨k, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [fourAxisSection, if_neg (not_lt.mpr hk.le), if_neg (not_lt.mpr hkB)]
    change mid k = 1/(2*D)
    rw [gap,he]
    simp
  · rintro _ ⟨t, ⟨ht,ht'⟩, rfl⟩
    unfold fourAxisSection
    split_ifs with h₁ h₂
    · apply le_trans _ (bound 0)
      simp only [mid,add_zero,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (by linarith) (by linarith) 2
    · have hright : mid B = C^2 / (2*C*(B+C)*(A+B+C)) := by
        dsimp only [mid]
        field_simp [hA.ne',hB.ne',hC.ne',hab.ne',hbc.ne',habc.ne']
        ring
      apply le_trans _ (bound B)
      rw [hright]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (by linarith) (by linarith) 2
    · exact bound t

-- In centered (t,x,y) coordinates the vertex heights of the normal
-- (h,a,b) are -a/2,a/2,h-b/2,h+b/2. The largest two minus the
-- smallest two give A+2*B+C. The three complementary pair sums give
-- the following diameter, hence all plane tests reduce to the prism
-- |h| ≤ 1, |a|+|b| ≤ 2, not just the median triangles.
theorem fourAxisSection_normal (h a b : ℝ) :
    max |2*h| (max |a+b| |a-b|) = max (2*|h|) (|a| + |b|) := by
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  apply le_antisymm
  · exact max_le (abs_add_le _ _) (by simpa [sub_eq_add_neg] using abs_add_le a (-b))
  · rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg ha,abs_of_nonneg hb]
      exact (le_abs_self _).trans (le_max_left _ _)
    · rw [abs_of_nonneg ha,abs_of_nonpos hb]
      exact (show a + -b ≤ |a-b| from le_abs_self _).trans (le_max_right _ _)
    · rw [abs_of_nonpos ha,abs_of_nonneg hb]
      linarith only [neg_abs_le (a-b),le_max_right |a+b| |a-b|]
    · rw [abs_of_nonpos ha,abs_of_nonpos hb]
      linarith only [neg_abs_le (a+b),le_max_left |a+b| |a-b|]
```
