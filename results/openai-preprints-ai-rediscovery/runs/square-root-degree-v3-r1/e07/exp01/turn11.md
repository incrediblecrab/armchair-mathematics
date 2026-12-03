```lean
namespace TriangleBarrier

private theorem collision_triangle {a b c : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hab : a + b - 1 ≤ c) (m : ℕ) :
    a^m + b^m - 1 ≤ c^m := by
  by_cases hca : a ≤ c
  · have h₁ := pow_le_pow_left₀ ha hca m
    have h₂ : b^m ≤ 1 := pow_le_one₀ hb hb'
    linarith
  by_cases hcb : b ≤ c
  · have h₁ := pow_le_pow_left₀ hb hcb m
    have h₂ : a^m ≤ 1 := pow_le_one₀ ha ha'
    linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have hA : a^m ≤ 1 := pow_le_one₀ ha ha'
    have hB : b^m ≤ 1 := pow_le_one₀ hb hb'
    have h₁ := mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr (le_of_not_ge hca))
    have h₂ := mul_le_mul_of_nonneg_left ih hc
    have h₃ := mul_le_mul_of_nonneg_right (le_of_not_ge hcb) (sub_nonneg.mpr hB)
    simp only [pow_succ]
    nlinarith only [h₁, h₂, h₃, hab]

theorem collision_margin {p q r : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hr' : r ≤ 1) (hr : r ≤ p+q) (m : ℕ) :
    (1-(1-p)^m)*(1-(1-q)^m) ≤
      1-(1-p)^(2*m)-(1-q)^(2*m)+(1-r)^(2*m) := by
  let a := (1-p)^m
  let b := (1-q)^m
  let c := (1-r)^m
  have ha : 0 ≤ a := pow_nonneg (by linarith) _
  have hb : 0 ≤ b := pow_nonneg (by linarith) _
  have hc : 0 ≤ c := pow_nonneg (by linarith) _
  have ha' : a ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hb' : b ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h : a+b-1 ≤ c := collision_triangle (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) m
  rw [Nat.mul_comm 2 m, pow_mul, pow_mul, pow_mul]
  change (1-a)*(1-b) ≤ 1-a^2-b^2+c^2
  by_cases hs : 1 ≤ a+b
  · have hh := mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ c+(a+b-1) by linarith)
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')]
  · have hh := mul_nonneg (add_nonneg ha hb) (show 0 ≤ 1-(a+b) by linarith)
    nlinarith only [hh, mul_nonneg ha hb, sq_nonneg c]

private theorem bernoulli_pair {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (m : ℕ) :
    (1-p)^m * (1+(m:ℝ)*p) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₀ : 0 ≤ (1-p)^m := pow_nonneg (by linarith) _
    have h₁ : 0 ≤ ((m:ℝ)+1)*p^2 := by positivity
    rw [pow_succ, Nat.cast_succ]
    nlinarith only [ih, mul_nonneg h₀ h₁]

theorem collision_scale {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (m : ℕ) :
    min 1 ((m:ℝ)*p) ≤ 2*(1-(1-p)^m) := by
  let v := (1-p)^m
  let t := (m:ℝ)*p
  have hv : 0 ≤ v := pow_nonneg (by linarith) _
  have h := bernoulli_pair hp hp' m
  change v*(1+t) ≤ 1 at h
  change min 1 t ≤ 2*(1-v)
  by_cases ht : 1 ≤ t
  · rw [min_eq_left ht]
    nlinarith only [h, mul_nonneg hv (sub_nonneg.mpr ht)]
  · rw [min_eq_right (le_of_not_ge ht)]
    by_cases hsmall : v ≤ 1/2
    · linarith
    · have h' : (0:ℝ) ≤ t := by dsimp [t]; positivity
      nlinarith only [h, mul_nonneg (show 0 ≤ 2*v-1 by linarith) h']

theorem signed_triangle_slack {p q r : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hr' : r ≤ 1) (hr : r ≤ p+q) (m : ℕ) :
    min 1 ((m:ℝ)*p) * min 1 ((m:ℝ)*q) ≤
      4*(1-(1-p)^(2*m)-(1-q)^(2*m)+(1-r)^(2*m)) := by
  have h := collision_margin hp hp' hq hq' hr' hr m
  have h₁ := collision_scale hp hp' m
  have h₂ := collision_scale hq hq' m
  have hn : 0 ≤ min 1 ((m:ℝ)*q) := le_min (by norm_num) (by positivity)
  have hm : 0 ≤ 2*(1-(1-p)^m) := by
    have u : (1-p)^m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    linarith
  nlinarith only [h, mul_le_mul h₁ h₂ hn hm]

-- K is the coordinate-collision kernel. If J has unit diagonal and
-- two-minus triangle defect at most L times the product of truncated
-- distances, then (J + 4L*K)/(1+4L) satisfies the two-minus triangle.
theorem collision_repair {p q r Jxy Jyz Jxz L : ℝ} (m : ℕ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hr' : r ≤ 1) (hr : r ≤ p+q) (hL : 0 ≤ L)
    (hJ : Jxy + Jyz - Jxz - 1 ≤
      L * (min 1 ((m:ℝ)*p) * min 1 ((m:ℝ)*q))) :
    (Jxy + 4*L*(1-p)^(2*m))/(1+4*L) +
    (Jyz + 4*L*(1-q)^(2*m))/(1+4*L) -
    (Jxz + 4*L*(1-r)^(2*m))/(1+4*L) ≤ 1 := by
  rw [← add_div, ← sub_div, div_le_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left
    (signed_triangle_slack hp hp' hq hq' hr' hr m) hL
  nlinarith only [hJ,h]

end TriangleBarrier
```
