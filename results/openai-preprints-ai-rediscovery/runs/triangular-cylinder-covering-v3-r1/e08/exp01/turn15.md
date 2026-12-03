```lean
theorem corner_tip_disk_fit (s x : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 1/5) (hx : 2*x^2 ≤ s^2) :
    (s-3/20)^2 + x^2 ≤ (3/20)^2 ∧
      2*((33/80 : ℝ)+3/20)^2 ≤ (1-s)^2 := by
  constructor
  · nlinarith only [hx, mul_nonneg hs (sub_nonneg.mpr hs')]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ 9/5-s by linarith)]

private theorem corner_tip_angular_ordered (a b U V : ℝ)
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 2)
    (hU : U^2*(1+b) ≤ 1+a+b) (hV : V^2*(1+a) ≤ 1+a+b) :
    U+V ≤ 11/4 := by
  let r := b/(1+b)
  have hp : 0 < 1+b := by linarith
  have hr : r*(1+b) = b := div_mul_cancel₀ _ hp.ne'
  have hr₀ : 0 ≤ r := div_nonneg hb hp.le
  have hr₁ : r ≤ 1 := (div_le_one hp).2 (by linarith)
  have hUs : U^2 ≤ 3-2*r := by
    apply (le_of_mul_le_mul_right _ hp : _ ≤ _)
    linarith
  have hVs : V^2 ≤ 1+r := by
    apply (le_of_mul_le_mul_right _ hp : _ ≤ _)
    nlinarith only [hV,hr,mul_nonneg (sq_nonneg V) (sub_nonneg.mpr hba),
      hba, hU, mul_nonneg hr₀ (sub_nonneg.mpr hba)] 
  have hu : U ≤ 7/4-r/2 := by
    by_contra! h
    have H := mul_self_lt_mul_self (show 0 ≤ 7/4-r/2 by linarith) h
    nlinarith only [H,hUs,sq_nonneg r,hr₀]
  have hv : V ≤ 1+r/2 := by
    by_contra! h
    have H := mul_self_lt_mul_self (show 0 ≤ 1+r/2 by linarith) h
    nlinarith only [H,hVs,sq_nonneg r]
  linarith

theorem corner_tip_two_shadows_price (a b U V : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 2) (hb : 0 ≤ b) (hb' : b ≤ 2)
    (hU : U^2*(1+b) ≤ 1+a+b) (hV : V^2*(1+a) ≤ 1+a+b) :
    (3/20 : ℝ)*(U+V) ≤ 33/80 := by
  rcases le_total b a with h | h
  · linarith only [corner_tip_angular_ordered a b U V hb h ha' hU hV]
  · have H := corner_tip_angular_ordered b a V U ha h hb' (by linarith only [hV])
        (by linarith only [hU])
    linarith only [H]
```
