```lean
noncomputable section

private def edgeMoment_clip (p q : ℝ) : ℝ :=
  (max p 0)^2 * (max q 0)^2

private theorem edgeMoment_clip_loss {p q d ε : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1) (hd : |d| ≤ ε) (he : ε ≤ 1) :
    (p+d)^2*(q-d)^2 ≤ edgeMoment_clip (p+d) (q-d) +
      (if min p q ≤ ε then 4*ε^2 else 0) := by
  obtain ⟨hl, hr⟩ := abs_le.mp hd
  have sqbound {a b : ℝ} (h₁ : -b ≤ a) (h₂ : a ≤ b) : a^2 ≤ b^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ b+a by linarith only [h₁])]
  have bound {a b : ℝ} (ha : -ε ≤ a) (ha' : a ≤ ε) (hb : -2 ≤ b) (hb' : b ≤ 2) :
      a^2*b^2 ≤ 4*ε^2 := by
    calc
      _ ≤ ε^2*(2:ℝ)^2 :=
        mul_le_mul (sqbound ha ha') (sqbound hb hb') (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hc : 0 ≤ edgeMoment_clip (p+d) (q-d) := by unfold edgeMoment_clip; positivity
  have he₀ := (abs_nonneg d).trans hd
  by_cases h : min p q ≤ ε
  · rw [if_pos h]
    by_cases h₁ : 0 ≤ p+d
    · by_cases h₂ : 0 ≤ q-d
      · rw [edgeMoment_clip, max_eq_left h₁, max_eq_left h₂]
        linarith only [sq_nonneg ε]
      · have hb := bound (a := q-d) (b := p+d) (by linarith) (by linarith)
            (by linarith) (by linarith)
        linarith only [hb, hc]
    · have hb := bound (a := p+d) (b := q-d) (by linarith) (by linarith)
          (by linarith) (by linarith)
      linarith only [hb, hc]
  · have h₁ := (lt_of_not_ge h).trans_le (min_le_left p q)
    have h₂ := (lt_of_not_ge h).trans_le (min_le_right p q)
    simp only [if_neg h, add_zero, edgeMoment_clip,
      max_eq_left (show 0 ≤ p+d by linarith), max_eq_left (show 0 ≤ q-d by linarith)]
    exact le_rfl

-- Along a chord, the unused third triangle coordinate is unchanged. The only
-- truncation error is therefore in a boundary strip of known marginal mass.
theorem edgeMoment_clipped_chord_test {p q y ε : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q ≤ 1) (hy : |y| ≤ 1)
    (he : 0 ≤ ε) (he' : ε ≤ 1) :
    ε^2 * ((p^2+q^2-4*p*q)*y^2 - (if min p q ≤ ε then 4 else 0)) ≤
      (edgeMoment_clip (p+ε*y) (q-ε*y) + edgeMoment_clip (p-ε*y) (q+ε*y)
        - 2*p^2*q^2)/2 := by
  have hd : |ε*y| ≤ ε := by
    rw [abs_mul, abs_of_nonneg he]
    simpa using mul_le_mul_of_nonneg_left hy he
  have h₁ := edgeMoment_clip_loss hp hq hs hd he'
  have h₂ := edgeMoment_clip_loss hp hq hs (d := -(ε*y)) (by simpa using hd) he'
  simp only [← sub_eq_add_neg, sub_neg_eq_add] at h₂
  by_cases h : min p q ≤ ε
  · simp only [if_pos h] at h₁ h₂ ⊢
    nlinarith only [h₁, h₂, sq_nonneg ((ε*y)^2)]
  · simp only [if_neg h] at h₁ h₂ ⊢
    nlinarith only [h₁, h₂, sq_nonneg ((ε*y)^2)]

end
```
