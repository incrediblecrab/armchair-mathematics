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
    convert H using 1 <;> simp
  · have hc : Continuous (fun x : ℝ => p*(x : ℂ)+q) := by fun_prop
    exact dyadic_fit_interval (hc.continuousOn.mul h₂) ha hab hb

theorem dyadic_fit_hinge_integral {X Y t : ℝ} (ht : t ∈ Icc X Y)
    (W W₁ W₂ : ℝ → ℂ)
    (h₀ : ∀ x ∈ Icc X Y, HasDerivAt W (W₁ x) x)
    (h₁ : ∀ x ∈ Icc X Y, HasDerivAt W₁ (W₂ x) x)
    (h₂ : ContinuousOn W₂ (Icc X Y)) (hY : W Y = 0) (hY₁ : W₁ Y = 0) :
    (∫ x in X..Y, dyadicFitHinge t x * W₂ x) = W t := by
  have hc : ContinuousOn (fun x => dyadicFitHinge t x * W₂ x) (Icc X Y) :=
    (dyadic_fit_hinge_continuous t).continuousOn.mul h₂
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
    have he : dyadicFitHinge t x = (1 : ℂ)*(x : ℂ) + -(t : ℂ) := by
      change ((max (x-t) 0 : ℝ) : ℂ) = _
      rw [max_eq_left (sub_nonneg.mpr hx.1), Complex.ofReal_sub, one_mul, sub_eq_add_neg]
    exact congrArg (fun z : ℂ => z * W₂ x) he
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
  have hiA : IntervalIntegrable (fun x => (p*(x : ℂ)+q)*W₂ x) volume X Y :=
    dyadic_fit_interval (hc.continuousOn.mul h₂) le_rfl hXY le_rfl
  have ha := dyadic_fit_affine_primitive le_rfl hXY le_rfl W W₁ W₂ h₀ h₁ h₂ p q
  simp only [hX, hX₁, hY, hY₁, mul_zero, sub_self] at ha
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (hiP S) hiA, hsum S hS, ha, sub_zero]

theorem dyadic_fit_energy_pairing {X Y E a V : ℝ} (hXY : X ≤ Y) (ha : 0 < a) (hV : 0 ≤ V)
    (f g : ℝ → ℂ) (hf : ContinuousOn f (Icc X Y)) (hg : ContinuousOn g (Icc X Y))
    (hE : (∫ x in X..Y, ‖f x‖^2) ≤ E) (hb : ∀ x ∈ Icc X Y, ‖g x‖ ≤ V) :
    ‖∫ x in X..Y, f x * g x‖ ≤ V/(2*a) * (E + (Y-X)*a^2) := by
  let B := V/(2*a)
  have hB : 0 ≤ B := div_nonneg hV (by positivity)
  have hpt (x : ℝ) (hx : x ∈ Icc X Y) : ‖f x * g x‖ ≤ B*(‖f x‖^2+a^2) := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _)).trans ?_
    dsimp only [B]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2*a)]
    nlinarith only [mul_nonneg hV (sq_nonneg (‖f x‖-a))]
  have ii {u : ℝ → ℝ} (hu : ContinuousOn u (Icc X Y)) : IntervalIntegrable u volume X Y := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le hXY]
  have hi : ContinuousOn (fun x => ‖f x‖^2) (Icc X Y) := hf.norm.pow 2
  have hmaj : ContinuousOn (fun x => B*(‖f x‖^2+a^2)) (Icc X Y) :=
    continuousOn_const.mul (hi.add continuousOn_const)
  calc
    _ ≤ ∫ x in X..Y, ‖f x * g x‖ := by
      rw [intervalIntegral.integral_of_le hXY, intervalIntegral.integral_of_le hXY]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ x in X..Y, B*(‖f x‖^2+a^2) :=
      intervalIntegral.integral_mono_on hXY (ii (hf.mul hg).norm) (ii hmaj) hpt
    _ = B*((∫ x in X..Y, ‖f x‖^2) + (Y-X)*a^2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (ii hi)
        (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => a^2) volume X Y)]
      simp [smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hE le_rfl) hB

theorem dyadic_fit_shell_from_energy {X σ δ C M : ℝ} (hX : 0 < X) (hC : 0 < C) (hM : 0 ≤ M)
    (S : Finset ℕ) (hS : ∀ n ∈ S, (n : ℝ) ∈ Icc X (2*X)) (v : ℕ → ℂ)
    (W W₁ W₂ : ℝ → ℂ)
    (h₀ : ∀ x ∈ Icc X (2*X), HasDerivAt W (W₁ x) x)
    (h₁ : ∀ x ∈ Icc X (2*X), HasDerivAt W₁ (W₂ x) x)
    (h₂ : ContinuousOn W₂ (Icc X (2*X)))
    (hleft : W X = 0 ∧ W₁ X = 0) (hright : W (2*X) = 0 ∧ W₁ (2*X) = 0)
    (hb : ∀ x ∈ Icc X (2*X), ‖W₂ x‖ ≤ M*X^(-σ-2))
    (p q : ℂ) (hfit : (∫ x in X..2*X, ‖dyadicFitPrimitive S v x - (p*(x : ℂ)+q)‖^2)
      ≤ C^2 * X^(4+2*δ)) :
    ‖∑ n ∈ S, v n * W (n : ℝ)‖ ≤ C*M*X^(1/2+δ-σ) := by
  let f (x : ℝ) := dyadicFitPrimitive S v x - (p*(x : ℂ)+q)
  let a := C * X^(3/2+δ)
  let V := M * X^(-σ-2)
  have ha : 0 < a := mul_pos hC (Real.rpow_pos_of_pos hX _)
  have hV : 0 ≤ V := mul_nonneg hM (Real.rpow_nonneg hX.le _)
  have hXY : X ≤ 2*X := by linarith
  have hf : Continuous f := by unfold f dyadicFitPrimitive dyadicFitHinge; fun_prop
  have hpow : X^(4+2*δ) = X^(1 : ℝ)*(X^(3/2+δ)*X^(3/2+δ)) := by
    rw [← Real.rpow_add hX, ← Real.rpow_add hX]
    congr 1 <;> ring
  have hE : (∫ x in X..2*X, ‖f x‖^2) ≤ (2*X-X)*a^2 := by
    refine hfit.trans_eq ?_
    dsimp only [a]
    rw [hpow, Real.rpow_one]
    ring
  have hscale : X^(1/2+δ-σ) = X^(1 : ℝ)*(X^(3/2+δ)*X^(-σ-2)) := by
    rw [← Real.rpow_add hX, ← Real.rpow_add hX]
    congr 1 <;> ring
  rw [← dyadic_fit_shell_identity hXY S hS v W W₁ W₂ h₀ h₁ h₂
    hleft.1 hleft.2 hright.1 hright.2 p q]
  refine (dyadic_fit_energy_pairing hXY ha hV f W₂ hf.continuousOn h₂ hE hb).trans_eq ?_
  calc
    _ = V*(2*X-X)*a := by field_simp [ha.ne'] <;> ring
    _ = _ := by dsimp only [V, a]; rw [hscale, Real.rpow_one]; ring
```
