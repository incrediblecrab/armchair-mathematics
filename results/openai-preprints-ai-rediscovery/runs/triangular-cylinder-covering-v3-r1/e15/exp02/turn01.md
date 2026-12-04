```lean
private theorem needle_secant_algebra (H D L K T J : ℝ)
    (hD : 0 ≤ D) (hDH : D ≤ H) (hH : H ≤ 3) (hT : 0 ≤ T)
    (he : (H-L-K)*D = T) (hj : (J-D)*D = T) :
    (L+K+T)*D^2 ≤ H*J^2 := by
  have hc : 0 ≤ D+2*H-D^2 := by
    nlinarith only [mul_nonneg hD (sub_nonneg.mpr (hDH.trans hH)), hDH]
  have hid : H*J^2-(L+K+T)*D^2 =
      H*(J-D)^2 + T*(D+2*H-D^2) := by
    linear_combination D*he + 2*H*hj
  exact sub_nonneg.mp (hid ▸ add_nonneg
    (mul_nonneg (hD.trans hDH) (sq_nonneg _)) (mul_nonneg hT hc))

theorem needle_optimal_kernel_secant (k s l : ℝ)
    (hk : 0 < k) (hk' : k^2 ≤ 2) (hl : 0 < l) (hs : |s|+l ≤ 1) :
    ((s+l)/Real.sqrt (k^2+(s+l)^2) - (s-l)/Real.sqrt (k^2+(s-l)^2))/(2*l)
      ≤ 1/Real.sqrt (l^2+k^2*(1+s^2)) := by
  let A := Real.sqrt (k^2+(s+l)^2)
  let B := Real.sqrt (k^2+(s-l)^2)
  let M := (A+B)/2
  let d := (A-B)/2
  let D := M^2-s^2
  have hA2 : A^2 = k^2+(s+l)^2 := Real.sq_sqrt (by positivity)
  have hB2 : B^2 = k^2+(s-l)^2 := Real.sq_sqrt (by positivity)
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hB : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hM : 0 < M := by dsimp [M]; positivity
  have hmajor (x : ℝ) : |x| < Real.sqrt (k^2+x^2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith only [sq_pos_of_pos hk])
  have h₁ := hmajor (s+l)
  have h₂ := hmajor (s-l)
  change |s+l| < A at h₁
  change |s-l| < B at h₂
  have hMp : 0 < M+s := by
    dsimp [M]; linarith only [h₁,h₂,neg_le_abs (s+l),neg_le_abs (s-l)]
  have hMm : 0 < M-s := by
    dsimp [M]; linarith only [h₁,h₂,le_abs_self (s+l),le_abs_self (s-l)]
  have hD : 0 < D := by dsimp [D]; nlinarith only [mul_pos hMp hMm]
  have hab₁ : |s+l| ≤ 1 := (abs_add_le _ _).trans (by rwa [abs_of_pos hl])
  have hab₂ : |s-l| ≤ 1 := (abs_sub _ _).trans (by rwa [abs_of_pos hl])
  have hbound : M^2 ≤ 3 := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) hab₁ 2
    have hv := pow_le_pow_left₀ (abs_nonneg _) hab₂ 2
    rw [sq_abs] at hu hv
    dsimp [M]
    nlinarith only [hu,hv,hk',hA2,hB2,sq_nonneg (A-B)]
  have hMd : M*d = s*l := by dsimp [M,d]; nlinarith only [hA2,hB2]
  have hadd : M^2+d^2 = k^2+s^2+l^2 := by
    dsimp [M,d]; nlinarith only [hA2,hB2]
  have hJ : A*B = M^2-d^2 := by dsimp [M,d]; ring
  have he : (s^2-d^2)*D = s^2*k^2 := by
    dsimp only [D]
    linear_combination s^2*hadd - (M*d+s*l)*hMd
  have hsq := needle_secant_algebra (M^2) D (l^2) (k^2) (s^2*k^2) (A*B)
    hD.le (by dsimp [D]; linarith only [sq_nonneg s]) hbound (by positivity)
    (by linear_combination he + D*hadd)
    (by rw [hJ]; convert he using 2 <;> dsimp [D] <;> ring)
  let R := Real.sqrt (l^2+k^2*(1+s^2))
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R^2 = l^2+k^2*(1+s^2) := Real.sq_sqrt (by positivity)
  have hmul : D*R ≤ M*(A*B) := by
    have hh : (D*R)^2 ≤ (M*(A*B))^2 := by
      rw [mul_pow D R, hR2]
      nlinarith only [hsq]
    nlinarith only [hh, mul_pos hM (mul_pos hA hB), mul_pos hD hR,
      sq_nonneg (D*R-M*(A*B))]
  have hnum : ((s+l)*B-(s-l)*A)*M = (2*l)*D := by
    have ea : A = M+d := by dsimp [M,d]; ring
    have eb : B = M-d := by dsimp [M,d]; ring
    rw [ea,eb]
    dsimp only [D]
    linear_combination -2*s*hMd
  change ((s+l)/A-(s-l)/B)/(2*l) ≤ 1/R
  calc
    _ = ((s+l)*B-(s-l)*A)/((2*l)*(A*B)) := by
      field_simp <;> ring
    _ = D/(M*(A*B)) := by
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      linear_combination (A*B)*hnum
    _ ≤ 1/R := (div_le_div_iff₀ (by positivity) hR).2 (by simpa using hmul)
```
