```lean
-- A one-vertex truncation of depth at most 1/10. The deleted vertex
-- is the top vertex for the slicing normal; k,l are the two
-- intermediate heights, after normalizing the full height to one.
-- The conclusion certifies a triangle or rhombus in one surviving
-- slice. Concavity then gives a tent under the slice-width function.
theorem cut_shallow_truncation_certificate {k l τ : ℝ}
    (hk : 0 ≤ k) (hkl : k ≤ l) (hl : l ≤ 1)
    (hτ : τ ∈ Icc 0 (1/10 : ℝ)) :
    let H := 1 - τ*(1-l)
    let g := fun z : ℝ => Real.sqrt (1-z*(1-z))
    (l < 1 ∧ l ≤ 1-τ ∧ 1-k ≤ 2*H*(1-l)) ∨
    (∃ b : ℝ, 0 < b ∧ b ≤ k ∧ b ≤ 1-τ ∧ k*l ≤ 2*H*b^2) ∨
    (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A+B = 1 ∧ A*k+B*l ≤ 1-τ ∧
      A*g k = B*g l ∧ g k + g l ≤ 2*H) := by
  dsimp only
  set H := 1 - τ*(1-l)
  set g := fun z : ℝ => Real.sqrt (1-z*(1-z))
  have hl0 := hk.trans hkl
  have hk1 := hkl.trans hl
  have hH : 9/10 ≤ H := by
    dsimp [H]
    nlinarith only [hτ.2, mul_nonneg hτ.1 hl0]
  by_cases hs : l ≤ 2/5
  · left
    refine ⟨by linarith, by linarith only [hs,hτ.2], ?_⟩
    nlinarith only [hk, hs, hH,
      mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hl)]
  right
  by_cases hb : 2/3 ≤ k
  · left
    refine ⟨min k (1-τ), lt_min (by linarith) (by linarith only [hτ.2]),
      min_le_left _ _, min_le_right _ _, ?_⟩
    rcases le_total k (1-τ) with h | h
    · rw [min_eq_left h]
      have h1 := mul_le_mul_of_nonneg_left hl hk
      have h2 := mul_nonneg (sub_nonneg.mpr hb) hk
      nlinarith only [h1,h2,hk,mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg k)]
    · rw [min_eq_right h]
      have h1 : k*l ≤ 1 := (mul_le_mul_of_nonneg_left hl hk).trans (by simpa using hk1)
      have h2 : (9/10 : ℝ)^2 ≤ (1-τ)^2 := by
        apply pow_le_pow_left₀ (by norm_num)
        linarith only [hτ.2]
      nlinarith only [h1,h2,mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg (1-τ))]
  right
  have hg (z : ℝ) (hz : z ∈ Icc 0 1) :
      1/2 ≤ g z ∧ g z ≤ 1 ∧ (g z)^2 = 1-z*(1-z) := by
    have hh : 0 ≤ 1-z*(1-z) := by nlinarith only [sq_nonneg (z-1/2)]
    have he : (g z)^2 = 1-z*(1-z) := Real.sq_sqrt hh
    have hn : 0 ≤ g z := Real.sqrt_nonneg _
    refine ⟨?_, ?_, he⟩
    · nlinarith only [he, hn, sq_nonneg (z-1/2), sq_nonneg (g z-1/2)]
    · exact (Real.sqrt_le_one.mpr (by nlinarith only
        [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]))
  obtain ⟨hka,hkb,hks⟩ := hg k ⟨hk,hk1⟩
  obtain ⟨hla,hlb,hls⟩ := hg l ⟨hl0,hl⟩
  have hd : 0 < g k + g l := by linarith
  let A := g l / (g k + g l)
  let B := g k / (g k + g l)
  have hA : 1/3 ≤ A := (le_div_iff₀ hd).mpr (by linarith only [hla,hkb])
  have hB : 0 ≤ B := div_nonneg (by linarith only [hka]) hd.le
  have hadd : A+B = 1 := by dsimp [A,B]; field_simp; ring
  refine ⟨A,B,by linarith,hB,hadd,?_,?_,?_⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hk1),
      mul_nonneg hB (sub_nonneg.mpr hl), hadd, le_of_not_ge hb, hτ.2]
  · dsimp [A,B]; ring
  · have hgain : l*(1-l) ≤ 2*(1-g l) := by
      nlinarith only [hls,sq_nonneg (1-g l)]
    have hτl : 4*τ ≤ l := by linarith only [le_of_not_ge hs,hτ.2]
    dsimp [H]
    nlinarith only [hgain, hkb,
      mul_nonneg (sub_nonneg.mpr hτl) (sub_nonneg.mpr hl)]
```
