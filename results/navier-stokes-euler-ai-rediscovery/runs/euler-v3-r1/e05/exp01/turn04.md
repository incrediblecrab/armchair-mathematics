```lean
namespace SwirlMoment

noncomputable def F (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ a in 0..s, 2 * a * f a

theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (F f) (2 * s * f s) s := by
  have hc : Continuous (fun a : ℝ => 2 * a * f a) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem primitive_nonneg {f : ℝ → ℝ} (hf : ∀ s, 0 ≤ f s) (s : ℝ) :
    0 ≤ F f s := by
  unfold F
  rcases le_total 0 s with hs | hs
  · exact intervalIntegral.integral_nonneg hs fun x hx =>
      mul_nonneg (mul_nonneg (by norm_num) hx.1) (hf x)
  · rw [intervalIntegral.integral_symm s 0, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hs fun x hx =>
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hx.2) (hf x))

theorem primitive_mono {f : ℝ → ℝ} (hc : Continuous f) (hf : ∀ s, 0 ≤ f s)
    {g h : ℝ} (hg : 0 ≤ g) (hgh : g ≤ h) : F f g ≤ F f h := by
  have c : Continuous (fun x : ℝ => 2 * x * f x) := by fun_prop
  have e := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (c.intervalIntegrable 0 g) (c.intervalIntegrable g h)
  have n : 0 ≤ ∫ x in g..h, 2 * x * f x :=
    intervalIntegral.integral_nonneg hgh fun x hx =>
      mul_nonneg (mul_nonneg (by norm_num) (hg.trans hx.1)) (hf x)
  unfold F
  linarith only [e, n]

theorem interval_flux {f G : ℝ → ℝ} {a b g : ℝ}
    (cf : Continuous f) (hf : ∀ s, 0 ≤ f s)
    (ha : 0 < a) (hab : a ≤ b) (hg : 0 ≤ g)
    (cG : ContinuousOn G (Icc a b)) (hG : ∀ x ∈ Icc a b, g ≤ G x) :
    F f g * (1 / a ^ 2 - 1 / b ^ 2) / 2 ≤
      ∫ x in a..b, F f (G x) / x ^ 3 := by
  have pos : ∀ x ∈ uIcc a b, 0 < x := by
    rw [uIcc_of_le hab]
    exact fun x hx => ha.trans_le hx.1
  have cF : Continuous (F f) := continuous_iff_continuousAt.mpr
    fun s => (primitive_deriv cf s).continuousAt
  have den : ∀ x ∈ uIcc a b, x ^ 3 ≠ 0 := fun x hx => pow_ne_zero 3 (pos x hx).ne'
  have ci : ContinuousOn (fun x : ℝ => F f g / x ^ 3) (uIcc a b) :=
    continuousOn_const.div (continuousOn_id.pow 3) den
  have cg' : ContinuousOn G (uIcc a b) := by rwa [uIcc_of_le hab]
  have cj : ContinuousOn (fun x : ℝ => F f (G x) / x ^ 3) (uIcc a b) :=
    (cF.comp_continuousOn cg').div (continuousOn_id.pow 3) den
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun x : ℝ => (-(F f g / 2)) / x ^ 2)
    (f' := fun x : ℝ => F f g / x ^ 3) (by
      intro x hx
      have hn := (pos x hx).ne'
      have hd : HasDerivAt (fun y : ℝ => -(F f g / 2) / y ^ 2)
          ((0 * x ^ 2 - -(F f g / 2) * (2 * x ^ 1 * 1)) / (x ^ 2) ^ 2) x :=
        (hasDerivAt_const x (-(F f g / 2))).div ((hasDerivAt_id x).pow 2)
          (pow_ne_zero 2 hn)
      have he : F f g / x ^ 3 =
          (0 * x ^ 2 - -(F f g / 2) * (2 * x ^ 1 * 1)) / (x ^ 2) ^ 2 := by
        field_simp [hn] <;> ring
      rw [he]
      exact hd) ci.intervalIntegrable
  calc
    _ = (-(F f g / 2)) / b ^ 2 - (-(F f g / 2)) / a ^ 2 := by
      simp only [div_eq_mul_inv]; ring
    _ = ∫ x in a..b, F f g / x ^ 3 := hi.symm
    _ ≤ _ := intervalIntegral.integral_mono_on hab ci.intervalIntegrable cj.intervalIntegrable
      fun x hx => div_le_div_of_nonneg_right (primitive_mono cf hf hg (hG x hx))
        (pow_nonneg (ha.le.trans hx.1) 3)

theorem weighted_deriv {f Q G : ℝ → ℝ} {x dq dg : ℝ}
    (cf : DifferentiableAt ℝ f (G x))
    (hQ : HasDerivAt Q dq x) (hG : HasDerivAt G dg x) :
    HasDerivAt (fun s => Q s * f (G s))
      (dq * f (G x) + Q x * (deriv f (G x) * dg)) x :=
  hQ.mul (cf.hasDerivAt.comp x hG)

theorem local_balance
    {Q G U W : ℝ → ℝ → ℝ → ℝ} {f : ℝ → ℝ} (cf : Differentiable ℝ f)
    {r z t qt qr qz gt gr gz ur wz : ℝ} (hr : r ≠ 0)
    (hQt : HasDerivAt (Q r z) qt t) (hQr : HasDerivAt (Q · z t) qr r)
    (hQz : HasDerivAt (Q r · t) qz z)
    (hGt : HasDerivAt (G r z) gt t) (hGr : HasDerivAt (G · z t) gr r)
    (hGz : HasDerivAt (G r · t) gz z)
    (hUr : HasDerivAt (U · z t) ur r) (hWz : HasDerivAt (W r · t) wz z)
    (transport : gt + U r z t * gr + W r z t * gz = 0)
    (source : qt + U r z t * qr + W r z t * qz = 2 * G r z t * gz / r ^ 4)
    (divfree : U r z t + r * ur + r * wz = 0) :
    deriv (fun s => r * (Q r z s * f (G r z s))) t +
      deriv (fun s => (s * U s z t) * (Q s z t * f (G s z t))) r +
      deriv (fun s => (r * W r s t) * (Q r s t * f (G r s t))) z =
      deriv (fun s => F f (G r s t)) z / r ^ 3 := by
  have ht := (weighted_deriv (cf _) hQt hGt).const_mul r
  have hu := ((hasDerivAt_id r).mul hUr).mul (weighted_deriv (cf _) hQr hGr)
  have hw := (hWz.const_mul r).mul (weighted_deriv (cf _) hQz hGz)
  simp only [Pi.mul_def, id_eq, one_mul] at hu hw
  have hF : HasDerivAt (fun s => F f (G r s t)) (2 * G r z t * f (G r z t) * gz) z :=
    (primitive_deriv cf.continuous _).comp z hGz
  have he : r * (qt + U r z t * qr + W r z t * qz) * f (G r z t) =
      2 * G r z t * f (G r z t) * gz / r ^ 3 := by
    rw [source]
    field_simp [hr] <;> ring
  rw [ht.deriv, hu.deriv, hw.deriv, hF.deriv]
  linear_combination he + (r * Q r z t * deriv f (G r z t)) * transport +
    (Q r z t * f (G r z t)) * divfree

theorem column_source {f G Gz : ℝ → ℝ} {r h : ℝ} (cf : Continuous f)
    (hG : ∀ z ∈ uIcc 0 h, HasDerivAt G (Gz z) z)
    (cd : ContinuousOn Gz (uIcc 0 h)) :
    (∫ z in 0..h, 2 * G z * f (G z) * Gz z / r ^ 3) =
      (F f (G h) - F f (G 0)) / r ^ 3 := by
  have cg : ContinuousOn G (uIcc 0 h) := fun z hz => (hG z hz).continuousAt.continuousWithinAt
  have c : ContinuousOn (fun z => 2 * G z * f (G z) * Gz z) (uIcc 0 h) :=
    ((continuousOn_const.mul cg).mul (cf.comp_continuousOn cg)).mul cd
  rw [sub_div]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => F f (G z) / r ^ 3)
  · intro z hz
    exact ((primitive_deriv cf (G z)).comp z (hG z hz)).div_const _
  · exact (c.div_const _).intervalIntegrable

end SwirlMoment
```
