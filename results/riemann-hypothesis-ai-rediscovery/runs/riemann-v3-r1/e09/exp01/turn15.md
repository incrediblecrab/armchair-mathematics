```lean
open MeasureTheory Set
open scoped BigOperators Interval

noncomputable def dyadicFitHinge (t x : ℝ) : ℂ :=
  ((max (x-t) 0 : ℝ) : ℂ)

theorem dyadic_fit_hinge_continuous (t : ℝ) : Continuous (dyadicFitHinge t) := by
  unfold dyadicFitHinge
  fun_prop

private theorem dyadic_fit_interval {X Y a b : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc X Y)) (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ Y) :
    IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hf.mono (fun x hx => ⟨ha.trans hx.1, hx.2.trans hb⟩)

theorem dyadic_fit_affine_primitive {X Y a b : ℝ} (ha : X ≤ a) (hab : a ≤ b) (hb : b ≤ Y)
    (W W₁ W₂ : ℝ → ℂ)
    (h₀ : ∀ x ∈ Icc X Y, HasDerivAt W (W₁ x) x)
    (h₁ : ∀ x ∈ Icc X Y, HasDerivAt W₁ (W₂ x) x)
    (h₂ : ContinuousOn W₂ (Icc X Y)) (p q : ℂ) :
    (∫ x in a..b, (p*(x : ℂ)+q)*W₂ x) =
      ((p*(b : ℂ)+q)*W₁ b - p*W b) - ((p*(a : ℂ)+q)*W₁ a - p*W a) := by
  let F (x : ℝ) := (p*(x : ℂ)+q)*W₁ x - p*W x
  change _ = F b - F a
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [uIcc_of_le hab] at hx
    have hxy : x ∈ Icc X Y := ⟨ha.trans hx.1, hx.2.trans hb⟩
    have hid : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x :=
      (hasDerivAt_id (x : ℂ)).comp_ofReal
    have H := ((((hid.const_mul p).add_const q).mul (h₁ x hxy)).sub ((h₀ x hxy).const_mul p))
    convert H using 1 <;> simp [F] <;> ring
  · have hc : Continuous (fun x : ℝ => p*(x : ℂ)+q) := by fun_prop
    exact dyadic_fit_interval (hc.continuousOn.mul h₂) ha hab hb

theorem dyadic_fit_hinge_integral {X Y t : ℝ} (ht : t ∈ Icc X Y)
    (W W₁ W₂ : ℝ → ℂ)
    (h₀ : ∀ x ∈ Icc X Y, HasDerivAt W (W₁ x) x)
    (h₁ : ∀ x ∈ Icc X Y, HasDerivAt W₁ (W₂ x) x)
    (h₂ : ContinuousOn W₂ (Icc X Y)) (hY : W Y = 0) (hY₁ : W₁ Y = 0) :
    (∫ x in X..Y, dyadicFitHinge t x * W₂ x) = W t := by
  have hc := (dyadic_fit_hinge_continuous t).continuousOn.mul h₂
  have hiL := dyadic_fit_interval hc le_rfl ht.1 ht.2
  have hiR := dyadic_fit_interval hc ht.1 ht.2 le_rfl
  have hL : (∫ x in X..t, dyadicFitHinge t x * W₂ x) = 0 := by
    calc
      _ = ∫ _ in X..t, (0 : ℂ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le ht.1] at hx
        simp [dyadicFitHinge, max_eq_right (sub_nonpos.mpr hx.2)]
      _ = 0 := by simp
  have hR : (∫ x in t..Y, dyadicFitHinge t x * W₂ x) =
      ∫ x in t..Y, ((1 : ℂ)*(x : ℂ) + -(t : ℂ))*W₂ x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht.2] at hx
    simp [dyadicFitHinge, max_eq_left (sub_nonneg.mpr hx.1), sub_eq_add_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR, hL, zero_add, hR,
    dyadic_fit_affine_primitive ht.1 ht.2 le_rfl W W₁ W₂ h₀ h₁ h₂, hY, hY₁]
  simp

noncomputable def dyadicFitPrimitive (S : Finset ℕ) (v : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ S, v n * dyadicFitHinge (n : ℝ) x

theorem dyadic_fit_shell_identity {X Y : ℝ} (hXY : X ≤ Y)
    (S : Finset ℕ) (hS : ∀ n ∈ S, (n : ℝ) ∈ Icc X Y) (v : ℕ → ℂ)
    (W W₁ W₂ : ℝ → ℂ)
    (h₀ : ∀ x ∈ Icc X Y, HasDerivAt W (W₁ x) x)
    (h₁ : ∀ x ∈ Icc X Y, HasDerivAt W₁ (W₂ x) x)
    (h₂ : ContinuousOn W₂ (Icc X Y))
    (hX : W X = 0) (hX₁ : W₁ X = 0) (hY : W Y = 0) (hY₁ : W₁ Y = 0)
    (p q : ℂ) :
    (∫ x in X..Y, (dyadicFitPrimitive S v x - (p*(x : ℂ)+q))*W₂ x) =
      ∑ n ∈ S, v n * W (n : ℝ) := by
  classical
  have hprim (T : Finset ℕ) : Continuous (dyadicFitPrimitive T v) := by
    unfold dyadicFitPrimitive dyadicFitHinge
    fun_prop
  have hiP (T : Finset ℕ) : IntervalIntegrable
      (fun x => dyadicFitPrimitive T v x * W₂ x) volume X Y :=
    dyadic_fit_interval ((hprim T).continuousOn.mul h₂) le_rfl hXY le_rfl
  have hsum : ∀ T : Finset ℕ, (∀ n ∈ T, (n : ℝ) ∈ Icc X Y) →
      (∫ x in X..Y, dyadicFitPrimitive T v x * W₂ x) =
        ∑ n ∈ T, v n * W (n : ℝ) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp [dyadicFitPrimitive]
    | @insert n T hn ih =>
      intro hall
      have ht := hall n (Finset.mem_insert_self _ _)
      have hi := dyadic_fit_interval
        (continuous_const.continuousOn.mul ((dyadic_fit_hinge_continuous (n : ℝ)).continuousOn.mul h₂))
        le_rfl hXY le_rfl (f := fun x => v n * (dyadicFitHinge (n : ℝ) x * W₂ x))
      have he (x : ℝ) : dyadicFitPrimitive (insert n T) v x * W₂ x =
          v n * (dyadicFitHinge (n : ℝ) x * W₂ x) + dyadicFitPrimitive T v x * W₂ x := by
        simp only [dyadicFitPrimitive, Finset.sum_insert hn, add_mul, mul_assoc]
      simp_rw [he]
      rw [intervalIntegral.integral_add hi (hiP T), intervalIntegral.integral_const_mul,
        dyadic_fit_hinge_integral ht W W₁ W₂ h₀ h₁ h₂ hY hY₁,
        ih (fun m hm => hall m (Finset.mem_insert_of_mem hm)), Finset.sum_insert hn]
  have hc : Continuous (fun x : ℝ => p*(x : ℂ)+q) := by fun_prop
  have hiA := dyadic_fit_interval (hc.continuousOn.mul h₂) le_rfl hXY le_rfl
  have ha := dyadic_fit_affine_primitive le_rfl hXY le_rfl W W₁ W₂ h₀ h₁ h₂ p q
  simp only [hX, hX₁, hY, hY₁, mul_zero, sub_self] at ha
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (hiP S) hiA, hsum S hS, ha, sub_zero]
```
