```lean
-- Pad the horizontal Gram matrix to diagonal (1,1), keeping its
-- off-diagonal entry. The diamond starting-point test actually holds
-- for ALL opposite-edge lengths. Any price for padding is confined to
-- slopes inside an explicit ellipse.
theorem sweptCone_padding (c u v : Space)
    (hc : ∀ i ∈ ({-(1/2),1/2} : Set ℝ), ∀ j ∈ ({-(1/2),1/2} : Set ℝ),
      ‖c+i • u+j • v‖ ≤ 1) :
    let g := inner ℝ u v
    let l := inner ℝ c u
    let r := inner ℝ c v
    |l+r| ≤ 1+g ∧ |l-r| ≤ 1-g ∧
    ∀ p q : ℝ,
      (1-‖u‖^2)/4 + (1-‖v‖^2)/4 ≤ (1-‖u‖^2)*p^2 + (1-‖v‖^2)*q^2 →
      ‖c+p • u+q • v‖^2 ≤
        (1 - |g|)/2 + p^2 + 2*g*p*q + q^2 + 2*l*p + 2*r*q := by
  intro g l r
  let E := fun i j : ℝ =>
    ‖c‖^2 + i^2*‖u‖^2 + j^2*‖v‖^2 + 2*i*l + 2*j*r + 2*i*j*g
  have expand (i j : ℝ) : ‖c+i • u+j • v‖^2 = E i j := by
    dsimp [E,l,r,g]
    simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_add_left, real_inner_smul_left, real_inner_smul_right]
    ring
  have low (i j : ℝ) : 0 ≤ E i j := by rw [← expand]; positivity
  have upper (i : ℝ) (hi : i ∈ ({-(1/2),1/2} : Set ℝ)) (j : ℝ)
      (hj : j ∈ ({-(1/2),1/2} : Set ℝ)) : E i j ≤ 1 := by
    rw [← expand]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hc i hi j hj) 2
  have pp := upper (1/2) (by simp) (1/2) (by simp)
  have mm := upper (-(1/2)) (by simp) (-(1/2)) (by simp)
  have pm := upper (1/2) (by simp) (-(1/2)) (by simp)
  have mp := upper (-(1/2)) (by simp) (1/2) (by simp)
  have Lpp := low (1/2) (1/2)
  have Lmm := low (-(1/2)) (-(1/2))
  have Lpm := low (1/2) (-(1/2))
  have Lmp := low (-(1/2)) (1/2)
  dsimp only [E] at pp mm pm mp Lpp Lmm Lpm Lmp
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linarith only [Lpp,pm,mp]
  · linarith only [Lmm,pm,mp]
  · linarith only [Lpm,pp,mm]
  · linarith only [Lmp,pp,mm]
  · intro p q h
    rw [expand]
    dsimp only [E]
    rcases le_total 0 g with hg | hg
    · rw [abs_of_nonneg hg]
      nlinarith only [pp,mm,h]
    · rw [abs_of_nonpos hg]
      nlinarith only [pm,mp,h]

-- Keep the exact extra headroom on the selected diamond face, rather
-- than throwing it away when the center is far from its side midpoint.
theorem sweptCone_diamond_surplus (g x y : ℝ) (hd : |x| + |y| = 1) :
    (1 - |g|)/2 + (1 + |g|)^2 * (|x|-1/2)^2 ≤
      x^2 + 2*g*x*y + y^2 - (1-g^2)*(|x|-1/2)^2 := by
  have hy : |y| = 1 - |x| := by linarith
  have hxy := neg_abs_le (g*x*y)
  rw [abs_mul, abs_mul, hy] at hxy
  have ex : x^2 = |x|^2 := (sq_abs x).symm
  have ey : y^2 = (1 - |x|)^2 := by rw [← hy,sq_abs]
  calc
    _ = |x|^2 - 2*|g| * |x| * (1-|x|) + (1-|x|)^2 -
        (1-g^2)*(|x|-1/2)^2 := by
          ring_nf
          simp only [sq_abs]
    _ ≤ _ := by rw [ex,ey]; linarith only [hxy]
```
