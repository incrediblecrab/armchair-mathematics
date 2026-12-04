```lean
def needleRectangle (e t : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| ≤ e*(1-t)/2 ∧ |p.2| ≤ e*t/2}

theorem needle_farthest_transverse {e a b : ℝ} (he : 0 ≤ e)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    IsGreatest {v : ℝ | ∃ p ∈ needleRectangle e a, ∃ q ∈ needleRectangle e b,
      v = (p.1-q.1)^2+(p.2-q.2)^2} (e^2/2*(1+(a+b-1)^2)) := by
  let X := fun t : ℝ => e*(1-t)/2
  let Y := fun t : ℝ => e*t/2
  have hX (t : ℝ) (ht : t ∈ Icc 0 1) : 0 ≤ X t :=
    div_nonneg (mul_nonneg he (sub_nonneg.mpr ht.2)) (by norm_num)
  have hY (t : ℝ) (ht : t ∈ Icc 0 1) : 0 ≤ Y t :=
    div_nonneg (mul_nonneg he ht.1) (by norm_num)
  have hv : (X a+X b)^2+(Y a+Y b)^2 = e^2/2*(1+(a+b-1)^2) := by
    dsimp [X,Y]
    ring
  have hd {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
      (x-y)^2 ≤ (A+B)^2 := by
    simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg (x-y)) ((abs_sub x y).trans (add_le_add hx hy)) 2
  constructor
  · refine ⟨(X a,Y a), ?_, (-X b,-Y b), ?_, ?_⟩
    · change |X a| ≤ X a ∧ |Y a| ≤ Y a
      simp [abs_of_nonneg (hX a ha), abs_of_nonneg (hY a ha)]
    · change |-X b| ≤ X b ∧ |-Y b| ≤ Y b
      simp [abs_of_nonneg (hX b hb), abs_of_nonneg (hY b hb)]
    · change _ = (X a-(-X b))^2+(Y a-(-Y b))^2
      simpa only [sub_neg_eq_add] using hv.symm
  · rintro _ ⟨p,hp,q,hq,rfl⟩
    rw [← hv]
    exact add_le_add (hd hp.1 hq.1) (hd hp.2 hq.2)

theorem needle_interval_cap_iff {e a b J : ℝ} (he : 0 ≤ e)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a < b) (hJ : 0 ≤ J) :
    (∀ p ∈ needleRectangle e a, ∀ q ∈ needleRectangle e b,
      Real.sqrt ((b-a)^2+((p.1-q.1)^2+(p.2-q.2)^2))*J ≤ b-a) ↔
    J ≤ (b-a)/Real.sqrt ((b-a)^2+e^2/2*(1+(a+b-1)^2)) := by
  have hg := needle_farthest_transverse he ha hb
  have hR : 0 < Real.sqrt ((b-a)^2+e^2/2*(1+(a+b-1)^2)) :=
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hab)) (by positivity))
  rw [le_div_iff₀ hR, mul_comm J]
  constructor
  · intro h
    obtain ⟨p,hp,q,hq,heq⟩ := hg.1
    rw [heq]
    exact h p hp q hq
  · intro h p hp q hq
    have hdist : (p.1-q.1)^2+(p.2-q.2)^2 ≤ e^2/2*(1+(a+b-1)^2) :=
      hg.2 ⟨p,hp,q,hq,rfl⟩
    exact (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (add_le_add_left hdist ((b-a)^2))) hJ).trans h

theorem needle_horizontal_load_cap {k s : ℝ} (hk : 0 < k) (hk' : k^2 ≤ 2) :
    Real.sqrt (k^2*(1+s^2))*(k^2/(Real.sqrt (k^2+s^2))^3) ≤ 1 := by
  let R := Real.sqrt (k^2+s^2)
  let H := Real.sqrt (k^2*(1+s^2))
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRs : R^2 = k^2+s^2 := Real.sq_sqrt (by positivity)
  have hHs : H^2 = k^2*(1+s^2) := Real.sq_sqrt (by positivity)
  have hh : (H*k^2)^2 ≤ (R^3)^2 := calc
    _ = k^6*(1+s^2) := by rw [mul_pow,hHs]; ring
    _ ≤ (k^2+s^2)^3 := by
      nlinarith only [mul_nonneg (by positivity : 0 ≤ k^4*s^2)
        (by linarith only [hk'] : 0 ≤ 3-k^2),
        mul_nonneg (sq_nonneg k) (pow_nonneg (sq_nonneg s) 2), pow_nonneg (sq_nonneg s) 3]
    _ = _ := by rw [← hRs]; ring
  change H*(k^2/R^3) ≤ 1
  rw [← mul_div_assoc, div_le_one (pow_pos hR 3)]
  by_contra! h
  have hm := mul_self_lt_mul_self (pow_pos hR 3).le h
  nlinarith only [hh,hm]

theorem needle_strict_mass_budget {k : ℝ} (hk : 0 < k) :
    Real.sqrt (1+k^2)*(∫ x : ℝ in 0..1, 2*x^2/Real.sqrt (k^2+x^2)) ≤
      1-(k^2/(1+k^2))/4 := by
  let D := Real.sqrt (1+k^2)
  let C := k^2/(1+k^2)
  have hDsq : D^2 = 1+k^2 := Real.sq_sqrt (by positivity)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hc : C*(1+k^2) = k^2 := div_mul_cancel₀ _ (by positivity)
  have hpoint (x : ℝ) (hx : x ∈ Icc 0 1) :
      D*(2*x^2/Real.sqrt (k^2+x^2)) ≤ 2*x-C*(x-x^3) := by
    let R := Real.sqrt (k^2+x^2)
    let q := D*x/R
    have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
    have hR2 : R^2 = k^2+x^2 := Real.sq_sqrt (by positivity)
    have hq : q*R = D*x := div_mul_cancel₀ _ hR.ne'
    have hqs : (1-q^2)*R^2 = k^2*(1-x^2) := by
      linear_combination hR2 - (q*R+D*x)*hq - x^2*hDsq
    have hnx : 0 ≤ 1-x^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1+x by linarith only [hx.1])]
    have hnr : R^2 ≤ 1+k^2 := by linarith only [hR2,hnx]
    have hm : (C*(1-x^2))*R^2 ≤ (1-q^2)*R^2 := calc
      _ ≤ (C*(1-x^2))*(1+k^2) := mul_le_mul_of_nonneg_left hnr (mul_nonneg hC hnx)
      _ = k^2*(1-x^2) := by linear_combination (1-x^2)*hc
      _ = _ := hqs.symm
    have hP : C*(1-x^2) ≤ 1-q^2 := by
      by_contra! h
      exact (not_lt_of_ge hm) (mul_lt_mul_of_pos_right h (sq_pos_of_pos hR))
    change D*(2*x^2/R) ≤ _
    rw [show D*(2*x^2/R) = 2*x*q by dsimp only [q]; ring]
    nlinarith only [mul_le_mul_of_nonneg_left hP hx.1, mul_nonneg hx.1 (sq_nonneg (1-q))]
  have hf : Continuous (fun x : ℝ => 2*x^2/Real.sqrt (k^2+x^2)) :=
    (show Continuous (fun x : ℝ => 2*x^2) by fun_prop).div
      (show Continuous (fun x : ℝ => Real.sqrt (k^2+x^2)) by fun_prop)
      (fun x => (Real.sqrt_pos.mpr (by positivity : 0 < k^2+x^2)).ne')
  have hg : Continuous (fun x : ℝ => 2*x-C*(x-x^3)) := by fun_prop
  have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
    (((continuous_const : Continuous (fun _ : ℝ => D)).mul hf).intervalIntegrable _ _)
    (hg.intervalIntegrable _ _) hpoint
  have hval : (∫ x : ℝ in 0..1, 2*x-C*(x-x^3)) = 1-C/4 := calc
    _ = ∫ x : ℝ in 0..1, 2*x^1-C*(x^1-x^3) := by simp
    _ = _ := by
      simp (disch := apply Continuous.intervalIntegrable <;> fun_prop) only
        [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, integral_pow] <;>
        norm_num <;> ring
  change (∫ x : ℝ in 0..1, D*(2*x^2/Real.sqrt (k^2+x^2))) ≤
    (∫ x : ℝ in 0..1, 2*x-C*(x-x^3)) at hle
  rwa [intervalIntegral.integral_const_mul, hval] at hle
```
