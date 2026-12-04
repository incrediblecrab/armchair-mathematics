```lean
noncomputable def needlePrice (w x : ℝ) : ℝ := 1 / Real.sqrt (1 + w^2*x)

theorem needle_tangent_identity (w x : ℝ) (hx : 0 ≤ x) :
    let t := Real.sqrt (1 + w^2*x)
    let h := Real.sqrt (1 + w^2/2)
    needlePrice w x = needlePrice w (1/2) - w^2*(x-1/2)/(2*h^3)
      + (t-h)^2*(t+2*h)/(2*h^3*t) := by
  intro t h
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hh : 0 < h := Real.sqrt_pos.2 (by positivity)
  have ht2 : t^2 = 1 + w^2*x := Real.sq_sqrt (by positivity)
  have hh2 : h^2 = 1 + w^2/2 := Real.sq_sqrt (by positivity)
  have he : w^2*(x-1/2) = t^2-h^2 := by rw [ht2, hh2]; ring
  unfold needlePrice
  rw [show w^2*(1/2) = w^2/2 by ring]
  change 1/t = 1/h - w^2*(x-1/2)/(2*h^3) + _
  rw [he]
  field_simp [ht.ne', hh.ne'] <;> ring

theorem needle_tangent (w x : ℝ) (hx : 0 ≤ x) :
    needlePrice w (1/2) - (w^2/(2*(Real.sqrt (1+w^2/2))^3))*(x-1/2)
      ≤ needlePrice w x := by
  rw [needle_tangent_identity w x hx]
  rw [show w^2 / (2*(Real.sqrt (1+w^2/2))^3) * (x-1/2) =
      w^2*(x-1/2)/(2*(Real.sqrt (1+w^2/2))^3) by ring]
  exact le_add_of_nonneg_right (by positivity)

theorem needle_symmetric_moment_bound (s e E J₁ J₂ L R : ℝ)
    (hs : 0 < s)
    (hleft : R^2*(1-4*s^2) - (1/24-2*s^4/3) ≤ R^2 - J₁ + R^2*e)
    (hright : R^2*(1-4*s^2) - (1/24-2*s^4/3) ≤ R^2 - J₂ + R^2*e)
    (h₁ : J₁ = 1/24+s*L+s^2*E) (h₂ : J₂ = 1/24-s*L+s^2*E) :
    E ≤ 4*R^2-2*s^2/3+R^2*e/s^2 := by
  have h : (E - (4*R^2-2*s^2/3))*s^2 ≤ R^2*e := by
    nlinarith only [hleft, hright, h₁, h₂]
  linarith only [(le_div_iff₀ (sq_pos_of_pos hs)).2 h]

theorem needle_weighted_price {m : ℕ} (a b X : Fin m → ℝ) (w : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hx : ∀ i, 0 ≤ X i)
    (hs : ∑ i, a i = 1) (hsmall : ∀ i, w^2 * X i ≤ 1) :
    let A := w^2/(2*(Real.sqrt (1+w^2/2))^3)
    needlePrice w (1/2) - A*((∑ i, a i*X i) - 1/2) + (∑ i, b i)/2 ≤
      ∑ i, (a i+b i)*needlePrice w (X i) := by
  intro A
  have hfloor (i : Fin m) : 1/2 ≤ needlePrice w (X i) := by
    have hp : 0 < 1+w^2*X i := by have := hx i; positivity
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hp)).2
    nlinarith only [Real.sq_sqrt hp.le, hsmall i, sq_nonneg (Real.sqrt (1+w^2*X i)-1)]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    add_le_add (mul_le_mul_of_nonneg_left (needle_tangent w (X i) (hx i)) (ha i))
      (mul_le_mul_of_nonneg_left (hfloor i) (hb i))
  have hid (i : Fin m) :
      a i * (needlePrice w (1/2) - A*(X i-1/2)) + b i*(1/2) =
        a i*(needlePrice w (1/2)+A/2) - (a i*X i)*A + b i/2 := by ring
  change (∑ i, (a i * (needlePrice w (1/2) - A*(X i-1/2)) + b i*(1/2))) ≤ _ at hsum
  simp_rw [hid, ← add_mul] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_div, hs, one_mul] at hsum
  linarith only [hsum]

theorem needle_cubic_exclusion (w M e E C : ℝ)
    (hw : 0 < w) (hM : 0 ≤ M) (he : 0 ≤ e) (hwM : w*M ≤ 1/8)
    (hm : E ≤ 4*(Real.sqrt (1/8)+w*M)^2-2*w^2/3+
      (Real.sqrt (1/8)+w*M)^2*e/w^2)
    (hc : needlePrice w (1/2) - w^2/(2*(Real.sqrt (1+w^2/2))^3)*(E-1/2)
      + e/2 ≤ C) :
    needlePrice w (1/2) + 3*e/8 - 2*M*w^3 ≤ C := by
  let R := Real.sqrt (1/8) + w*M
  let A := w^2/(2*(Real.sqrt (1+w^2/2))^3)
  have hq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/8)
  have hr₀ := Real.sqrt_nonneg (1/8 : ℝ)
  have hr₁ : Real.sqrt (1/8 : ℝ) ≤ 3/8 := by nlinarith only [hq, hr₀]
  have hp := mul_nonneg hw.le hM
  have hR : R^2 ≤ 1/4 := by
    dsimp [R]
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 1/2-(Real.sqrt (1/8)+w*M))
      (by linarith : 0 ≤ 1/2+(Real.sqrt (1/8)+w*M))]
  have hlin : 4*R^2 - 1/2 ≤ 4*(w*M) := by
    dsimp [R]
    nlinarith only [hq, mul_nonneg (sub_nonneg.mpr hr₁) hp,
      mul_nonneg (sub_nonneg.mpr hwM) hp]
  have hE : E - 1/2 ≤ 4*(w*M) + (e/4)/w^2 := by
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR he) (sq_nonneg w)
    rw [show (1/4 : ℝ)*e = e/4 by ring] at hdiv
    change E ≤ 4*R^2-2*w^2/3+R^2*e/w^2 at hm
    linarith only [hdiv, hlin, hm, sq_nonneg w]
  have hroot : 1 ≤ Real.sqrt (1+w^2/2) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg w])
  have hd : 1 ≤ (Real.sqrt (1+w^2/2))^3 := one_le_pow₀ hroot
  have hA₀ : 0 ≤ A := by dsimp [A]; positivity
  have hA₁ : A ≤ w^2/2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(Real.sqrt (1+w^2/2))^3)).2
    nlinarith only [mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hd)]
  have hstep := (mul_le_mul_of_nonneg_left hE hA₀).trans
    (mul_le_mul_of_nonneg_right hA₁ (by positivity : 0 ≤ 4*(w*M)+(e/4)/w^2))
  have heq : w^2/2*(4*(w*M)+(e/4)/w^2) = 2*M*w^3+e/8 := by
    field_simp [hw.ne'] <;> ring
  rw [heq] at hstep
  change needlePrice w (1/2) - A*(E-1/2) + e/2 ≤ C at hc
  linarith only [hc, hstep]

theorem needle_zero_excess_rigidity (M E : ℝ)
    (h : ∀ s ∈ Set.Ioo (0 : ℝ) (1/2),
      E ≤ 4*(Real.sqrt (1/8)+s*M)^2-2*s^2/3) : E ≤ 1/2 := by
  let F : ℝ → ℝ := fun s => 4*(Real.sqrt (1/8)+s*M)^2-2*s^2/3
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hclosed : IsClosed {s : ℝ | E ≤ F s} := isClosed_le continuous_const hF
  have hi : Set.Ioo (0 : ℝ) (1/2) ⊆ {s : ℝ | E ≤ F s} := fun s hs => h s hs
  have hc := closure_minimal hi hclosed
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1/2)] at hc
  have h₀ : E ≤ F 0 := hc (by constructor <;> norm_num)
  dsimp [F] at h₀
  nlinarith only [h₀, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/8)]
```
