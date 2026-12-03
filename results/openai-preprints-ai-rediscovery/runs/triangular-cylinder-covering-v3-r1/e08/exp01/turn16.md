```lean
private theorem corner_tip_angular_ordered (a b U V : ℝ)
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 2)
    (hU : U^2*(1+b) ≤ 1+a+b) (hV : V^2*(1+a) ≤ 1+a+b) :
    U+V ≤ 11/4 := by
  let r := b/(1+b)
  have hp : 0 < 1+b := by linarith
  have hp' : 0 < 1+a := by linarith
  have hr : r*(1+b) = b := div_mul_cancel₀ _ hp.ne'
  have hr₀ : 0 ≤ r := div_nonneg hb hp.le
  have hr₁ : r ≤ 1 := (div_le_one hp).2 (by linarith)
  have hUs : U^2 ≤ 3-2*r := by
    apply (le_of_mul_le_mul_right _ hp : _ ≤ _)
    linarith
  have hVs : V^2 ≤ 1+r := by
    apply (le_of_mul_le_mul_right _ hp' : _ ≤ _)
    nlinarith only [hV,hr,mul_nonneg hr₀ (sub_nonneg.mpr hba)]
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

theorem corner_tip_joint_slopes (s t x X y Y : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ 1/5) (ht : 4/5 ≤ t) (ht' : t ≤ 1)
    (hx : |x| ≤ s/Real.sqrt 2) (hX : |X| ≤ t/Real.sqrt 2)
    (hy : |y| ≤ (1-s)/Real.sqrt 2) (hY : |Y| ≤ (1-t)/Real.sqrt 2) :
    ((X-x)/(t-s))^2 ≤ 2 ∧ ((Y-y)/(t-s))^2 ≤ 2 := by
  have hD : 0 < t-s := by linarith
  have hr : 0 < Real.sqrt 2 := by positivity
  have hr₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have bound (z Z u v : ℝ) (hz : |z| ≤ u/Real.sqrt 2)
      (hZ : |Z| ≤ v/Real.sqrt 2) (huv : u+v ≤ 2*(t-s)) :
      ((Z-z)/(t-s))^2 ≤ 2 := by
    have H : |Z-z| ≤ (v+u)/Real.sqrt 2 := by
      rw [add_div]
      exact (abs_sub _ _).trans (add_le_add hZ hz)
    have H' := (le_div_iff₀ hr).1 H
    have h : |(Z-z)/(t-s)| ≤ Real.sqrt 2 := by
      rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
      apply (le_of_mul_le_mul_right _ hr : _ ≤ _)
      calc
        _ ≤ v+u := H'
        _ ≤ 2*(t-s) := by linarith
        _ = _ := by linear_combination -(t-s)*hr₂
    simpa [sq_abs, hr₂] using pow_le_pow_left₀ (abs_nonneg _) h 2
  exact ⟨bound x X s t hx hX (by linarith),
    bound y Y (1-s) (1-t) hy hY (by linarith)⟩
```
