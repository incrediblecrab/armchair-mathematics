```lean
-- At layer height e*d/2 put x = 2*X, so t = 1 + e*d/2 - x/2.
-- The transverse coordinate v = 2*Y depends on the layer; y bounds |v|
-- independently of the layer. These are sufficient pyramid membership tests.
theorem capLayer_fit (a e f x y v d : ℝ)
    (ha : 0 ≤ a) (he : 0 ≤ e) (hf : |f| ≤ 1) (hv : |v| ≤ y)
    (hd : 0 ≤ d) (hx : (1-a+e)*d ≤ x) (hy : 2*a*d ≤ 2-x-y) :
    let t := 1 + e*d/2 - x/2
    (1-a)*(d/2) ≤ 1-t ∧
      a*(1+f)*(d/2) ≤ t+v/2 ∧ a*(1-f)*(d/2) ≤ t-v/2 := by
  dsimp only
  obtain ⟨hf₁,hf₂⟩ := abs_le.mp hf
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  have hp := mul_le_mul_of_nonneg_left (show 1+f ≤ 2 by linarith) (mul_nonneg ha hd)
  have hm := mul_le_mul_of_nonneg_left (show 1-f ≤ 2 by linarith) (mul_nonneg ha hd)
  have hed := mul_nonneg he hd
  exact ⟨by linarith only [hx], by nlinarith only [hp,hy,hv₁,hed],
    by nlinarith only [hm,hy,hv₂,hed]⟩

-- Uniform *strict* improvement on a positive-measure patch. Reflect Y so f≥0.
-- If x∈[15/16,31/32] and cos(phi)≥1/2, the spherical envelope
-- y=sqrt(1-x²)*cos(phi) belongs to [1/10,1/2]. The actual v may shrink
-- all the way to zero without invalidating the improvement.
theorem capLayer_strict_patch (a e f x y v r : ℝ)
    (ha : 1/7 ≤ a) (ha' : a ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1/100)
    (hf : 0 ≤ f) (hf' : f ≤ 1) (hx : 15/16 ≤ x) (hx' : x ≤ 31/32)
    (hy : 1/10 ≤ y) (hy' : y ≤ 1/2) (hv : 0 ≤ v) (hv' : v ≤ y)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hroof : 2*a*r ≤ 2-x-y) :
    let d := r + 1/20
    (1-a+e)*d ≤ x ∧ a*(1+f)*d ≤ 2-x+v ∧ a*(1-f)*d ≤ 2-x-v := by
  let d := r + 1/20
  change (1-a+e)*d ≤ x ∧ a*(1+f)*d ≤ 2-x+v ∧ a*(1-f)*d ≤ 2-x-v
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have had : 0 ≤ a*d := mul_nonneg (by linarith) hd
  have h₀ := mul_le_mul_of_nonneg_right
    (show 1-a+e ≤ 6/7+1/100 by linarith) hd
  have h₁ := mul_le_mul_of_nonneg_left (show 1+f ≤ 2 by linarith) had
  have h₂ := mul_le_mul_of_nonneg_left (show 1-f ≤ 1 by linarith) had
  dsimp only [d] at h₀ h₁ h₂ ⊢
  exact ⟨by linarith only [h₀,hr',hx],
    by nlinarith only [h₁,hroof,ha',hy,hv],
    by nlinarith only [h₂,hroof,ha',hx',hy',hv']⟩
```
