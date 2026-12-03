```lean
theorem corner_two_sums_fiber (s t : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let I := {x : ℝ | 0 ≤ x ∧ 0 ≤ s-x ∧ 0 ≤ t-x ∧ 0 ≤ 1-s-t+x}
    (volume I).toReal = min (min s (1-s)) (min t (1-t)) ∧
      (2/3 : ℝ) * (6*s*(1-s)) * (6*t*(1-t)) ≤ 6*(volume I).toReal := by
  intro I
  have he : I = Icc (max 0 (s+t-1)) (min s t) := by
    ext x
    change (0 ≤ x ∧ 0 ≤ s-x ∧ 0 ≤ t-x ∧ 0 ≤ 1-s-t+x) ↔ _
    simp only [mem_Icc, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨h₁,h₂,h₃,h₄⟩
      exact ⟨⟨h₁,by linarith⟩,by linarith,by linarith⟩
    · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      exact ⟨h₁,by linarith,by linarith,by linarith⟩
  have hlen : min s t - max 0 (s+t-1) = min (min s (1-s)) (min t (1-t)) := by
    rcases le_total s t with h | h <;> rcases le_total (s+t) 1 with j | j <;> grind
  have hn : 0 ≤ min s t - max 0 (s+t-1) := by
    rw [hlen]
    exact le_min (le_min hs (sub_nonneg.mpr hs')) (le_min ht (sub_nonneg.mpr ht'))
  rw [he, Real.volume_Icc, ENNReal.toReal_ofReal hn, hlen]
  refine ⟨rfl, ?_⟩
  have h₁ : 4*(s*(1-s))*(t*(1-t)) ≤ s*(1-s) := by
    nlinarith only [mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hs')) (sq_nonneg (2*t-1))]
  have h₂ : 4*(s*(1-s))*(t*(1-t)) ≤ t*(1-t) := by
    nlinarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (2*s-1))]
  have h : 4*(s*(1-s))*(t*(1-t)) ≤ min (min s (1-s)) (min t (1-t)) := by
    apply le_min
    · exact le_min (by nlinarith only [h₁,sq_nonneg s])
        (by nlinarith only [h₁,sq_nonneg (1-s)])
    · exact le_min (by nlinarith only [h₂,sq_nonneg t])
        (by nlinarith only [h₂,sq_nonneg (1-t)])
  linarith only [h]
```
