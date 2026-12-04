```lean
private lemma fan_weighted_square {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (a b : ℝ) :
    (p*a + q*b)^2 ≤ p*a^2 + q*b^2 := by
  calc
    (p*a + q*b)^2 ≤ (p+q)*(p*a^2 + q*b^2) := by
      nlinarith only [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (a-b))]
    _ ≤ 1*(p*a^2 + q*b^2) :=
      mul_le_mul_of_nonneg_right hpq
        (add_nonneg (mul_nonneg hp (sq_nonneg a)) (mul_nonneg hq (sq_nonneg b)))
    _ = _ := one_mul _

-- Wedge coordinates X = λ₃ + λ₂/s, Y = λ₃ + λ₁/t.
-- For the middle cell X ≥ a, Y ≥ b, use barycentric translation weights
-- (0, t*(b-d), s*(a-d), d), leaving a homothetic simplex of scale 1-c.
lemma fan_anchor_certificate {s t a b : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcap : s*a + t*b ≤ 1) :
    ∃ d ∈ Icc (0 : ℝ) (min a b), ∃ c ∈ Icc (0 : ℝ) 1,
      c = s*(a-d) + t*(b-d) + d ∧
      c^2 ≤ s*a^2 + t*b^2 ∧
      1/2 ≤ s*a^2 + t*b^2 + (1-c)^2 := by
  suffices h : ∃ d ∈ Icc (0 : ℝ) (min a b),
      s*(a-d) + t*(b-d) + d ≤ 1 ∧
      (s*(a-d) + t*(b-d) + d)^2 ≤ s*a^2 + t*b^2 by
    obtain ⟨d, hd, hc, hsq⟩ := h
    let c := s*(a-d) + t*(b-d) + d
    have hc₀ : 0 ≤ c := add_nonneg
      (add_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr (hd.2.trans (min_le_left _ _))))
        (mul_nonneg ht.1 (sub_nonneg.mpr (hd.2.trans (min_le_right _ _))))) hd.1
    have hc₂ : c^2 ≤ s*a^2 + t*b^2 := hsq
    refine ⟨d, hd, c, ⟨hc₀, hc⟩, rfl, hc₂, ?_⟩
    nlinarith only [hc₂, sq_nonneg (c-1/2)]
  by_cases hst : s+t ≤ 1
  · refine ⟨0, ⟨le_rfl, le_min ha hb⟩, ?_, ?_⟩
    · simpa using hcap
    · simpa using fan_weighted_square hs.1 ht.1 hst a b
  · by_cases hab : a ≤ b
    · refine ⟨a, ⟨ha, le_min le_rfl hab⟩, ?_⟩
      rw [show s*(a-a) + t*(b-a) + a = (1-t)*a + t*b by ring]
      have hcoef : 0 ≤ s-(1-t) := by linarith
      have hj := fan_weighted_square (sub_nonneg.mpr ht.2) ht.1
        (show 1-t+t ≤ 1 by linarith) a b
      constructor
      · nlinarith only [hcap, mul_nonneg hcoef ha]
      · nlinarith only [hj, mul_nonneg hcoef (sq_nonneg a)]
    · refine ⟨b, ⟨hb, le_min (le_of_not_ge hab) le_rfl⟩, ?_⟩
      rw [show s*(a-b) + t*(b-b) + b = s*a + (1-s)*b by ring]
      have hcoef : 0 ≤ t-(1-s) := by linarith
      have hj := fan_weighted_square hs.1 (sub_nonneg.mpr hs.2)
        (show s+(1-s) ≤ 1 by linarith) a b
      constructor
      · nlinarith only [hcap, mul_nonneg hcoef hb]
      · nlinarith only [hj, mul_nonneg hcoef (sq_nonneg b)]
```
