```lean
open scoped ENNReal

theorem sweptCone_arcsine_lintegral :
    (∫⁻ x : ℝ, ENNReal.ofReal ((Real.sqrt (1-x^2))⁻¹)) = ENNReal.ofReal Real.pi := by
  let S := Ioo (-1 : ℝ) 1
  let f := fun x : ℝ => ENNReal.ofReal ((Real.sqrt (1-x^2))⁻¹)
  have hs : MeasurableSet S := measurableSet_Ioo
  have cut : S.indicator f = f := by
    funext x
    by_cases hx : x ∈ S
    · exact indicator_of_mem hx f
    · rw [indicator_of_notMem hx]
      have h : x ≤ -1 ∨ 1 ≤ x := by
        by_contra! h
        exact hx ⟨h.1,h.2⟩
      have hn : 1-x^2 ≤ 0 := by
        rcases h with h | h
        · nlinarith only [sq_nonneg (x+1),h]
        · nlinarith only [sq_nonneg (x-1),h]
      simp [f,Real.sqrt_eq_zero_of_nonpos hn]
  have hi : Real.arcsin '' S = Ioo (Real.arcsin (-1)) (Real.arcsin 1) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      change -1 < x ∧ x < 1 at hx
      have hxc : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
      exact ⟨Real.strictMonoOn_arcsin (by norm_num) hxc hx.1,
        Real.strictMonoOn_arcsin hxc (by norm_num) hx.2⟩
    · intro hz
      obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
        Real.continuous_arcsin.continuousOn ⟨hz.1.le,hz.2.le⟩
      refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,he⟩
      · rintro rfl
        exact hz.1.ne he
      · rintro rfl
        exact hz.2.ne' he
  have hd (x : ℝ) (hx : x ∈ S) :
      HasDerivWithinAt Real.arcsin ((Real.sqrt (1-x^2))⁻¹) S x := by
    simpa only [one_div] using
      (Real.hasDerivAt_arcsin (ne_of_gt hx.1) (ne_of_lt hx.2)).hasDerivWithinAt (s := S)
  have hj : InjOn Real.arcsin S := by
    intro x hx y hy he
    exact Real.strictMonoOn_arcsin.injOn
      (show x ∈ Icc (-1 : ℝ) 1 from ⟨hx.1.le,hx.2.le⟩)
      (show y ∈ Icc (-1 : ℝ) 1 from ⟨hy.1.le,hy.2.le⟩) he
  have jac := lintegral_image_eq_lintegral_abs_deriv_mul hs hd hj (fun _ => 1)
  calc
    _ = ∫⁻ x in S, f x := by
      change (∫⁻ x, f x) = _
      rw [← lintegral_indicator hs,cut]
    _ = ∫⁻ _ in Real.arcsin '' S, (1 : ℝ≥0∞) := by
      rw [jac]
      apply lintegral_congr
      intro x
      simp [f,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    _ = _ := by
      rw [hi,Real.arcsin_neg_one,Real.arcsin_one]
      simp [Real.volume_Ioo,show Real.pi/2 - -(Real.pi/2) = Real.pi by ring]

theorem sweptCone_line_integral (M Q z : ℝ) (hQ : 0 < Q) :
    (∫⁻ t : ℝ, ENNReal.ofReal ((Real.sqrt (M-Q*(t-z)^2))⁻¹)) =
      if 0 < M then ENNReal.ofReal ((Real.sqrt Q)⁻¹) * ENNReal.ofReal Real.pi else 0 := by
  by_cases hM : 0 < M
  · rw [if_pos hM]
    let r := Real.sqrt M / Real.sqrt Q
    have hm := Real.sqrt_pos.mpr hM
    have hq := Real.sqrt_pos.mpr hQ
    have hr : 0 < r := div_pos hm hq
    have hrs : Q*r^2 = M := by
      dsimp [r]
      rw [div_pow,Real.sq_sqrt hQ.le,Real.sq_sqrt hM.le]
      field_simp
    let T := fun x : ℝ => z+r*x
    have hd (x : ℝ) (_ : x ∈ (univ : Set ℝ)) : HasDerivWithinAt T r univ x := by
      have H := ((hasDerivAt_id x).const_mul r).const_add z
      simpa [T] using H.hasDerivWithinAt (s := univ)
    have hj : InjOn T univ := by
      intro x _ y _ he
      exact mul_left_cancel₀ hr.ne' (add_left_cancel he : r*x = r*y)
    have hu : T '' univ = univ := by
      apply Set.eq_univ_of_forall
      intro y
      refine ⟨(y-z)/r,mem_univ _,?_⟩
      dsimp [T]
      field_simp <;> ring
    let f := fun t : ℝ => ENNReal.ofReal ((Real.sqrt (M-Q*(t-z)^2))⁻¹)
    have jac := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hd hj f
    rw [hu] at jac
    simp only [Measure.restrict_univ] at jac
    have he (x : ℝ) : ENNReal.ofReal |r| * f (T x) =
        ENNReal.ofReal ((Real.sqrt Q)⁻¹) * ENNReal.ofReal ((Real.sqrt (1-x^2))⁻¹) := by
      have hp : M-Q*(T x-z)^2 = M*(1-x^2) := by
        dsimp [T]
        rw [add_sub_cancel_left,mul_pow,← mul_assoc,hrs]
        ring
      dsimp only [f]
      rw [hp,Real.sqrt_mul hM.le,abs_of_pos hr,← ENNReal.ofReal_mul hr.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hq.le)]
      congr 1
      calc
        _ = (Real.sqrt M * (Real.sqrt M)⁻¹) *
            ((Real.sqrt Q)⁻¹ * (Real.sqrt (1-x^2))⁻¹) := by
              simp only [r,div_eq_mul_inv,mul_inv_rev]
              ring
        _ = _ := by rw [mul_inv_cancel₀ hm.ne',one_mul]
    change (∫⁻ t, f t) = _
    rw [jac]
    simp_rw [he]
    rw [lintegral_const_mul' _ _ (by simp),sweptCone_arcsine_lintegral]
  · rw [if_neg hM]
    have hn (t : ℝ) : M-Q*(t-z)^2 ≤ 0 :=
      sub_nonpos.mpr ((not_lt.mp hM).trans (mul_nonneg hQ.le (sq_nonneg _)))
    simp [Real.sqrt_eq_zero_of_nonpos (hn _)]

noncomputable def sweptConeKernel (g R x y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt ((1-g^2)*R^2-x^2-2*g*x*y-y^2))⁻¹)

theorem sweptCone_ellipse_marginal (g R a y : ℝ) (hg : |g| < 1) (hR : 0 ≤ R) :
    (∫⁻ x : ℝ, sweptConeKernel g R (x-a) y) =
      if |y| < R then ENNReal.ofReal Real.pi else 0 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hg
  have hpos : 0 < 1-g^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hl)]
  have hiff : 0 < (1-g^2)*(R^2-y^2) ↔ |y| < R := by
    rw [mul_pos_iff_of_pos_left hpos]
    constructor
    · intro h
      by_contra! h'
      have H := pow_le_pow_left₀ hR h' 2
      rw [sq_abs] at H
      linarith
    · intro h
      have H : 0 < R + |y| := by linarith [abs_nonneg y]
      nlinarith only [mul_pos (sub_pos.mpr h) H,sq_abs y]
  have he (x : ℝ) : (1-g^2)*R^2-(x-a)^2-2*g*(x-a)*y-y^2 =
      (1-g^2)*(R^2-y^2) - 1*(x-(a-g*y))^2 := by ring
  unfold sweptConeKernel
  simp_rw [he]
  rw [sweptCone_line_integral _ _ _ zero_lt_one]
  by_cases hy : |y| < R
  · simp [hy,hiff.mpr hy]
  · have hn : ¬ 0 < (1-g^2)*(R^2-y^2) := fun h => hy (hiff.mp h)
    rw [if_neg hn,if_neg hy]

theorem sweptCone_clipped_marginal (g R a y L : ℝ) (hg : |g| < 1) (hR : 0 ≤ R)
    (hL : |a| + R ≤ L) :
    (∫⁻ x in Icc (-L) L, sweptConeKernel g R (x-a) y) =
      if |y| < R then ENNReal.ofReal Real.pi else 0 := by
  rw [← sweptCone_ellipse_marginal g R a y hg hR, ← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Icc (-L) L
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx]
    have hLx : L < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
    have ht := abs_add_le (x-a) a
    rw [sub_add_cancel] at ht
    have hrx : R ≤ |x-a| := by linarith
    have hs := pow_le_pow_left₀ hR hrx 2
    rw [sq_abs] at hs
    obtain ⟨hl,hu⟩ := abs_lt.mp hg
    have hp : 0 ≤ 1-g^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hu) (sub_pos.mpr hl)]
    have hn : (1-g^2)*R^2-(x-a)^2-2*g*(x-a)*y-y^2 ≤ 0 := by
      nlinarith only [mul_nonneg hp (sub_nonneg.mpr hs),sq_nonneg (y+g*(x-a))]
    simp [sweptConeKernel,Real.sqrt_eq_zero_of_nonpos hn]

theorem sweptCone_oblique_lintegral (g R h x y p q : ℝ) (S : Set ℝ)
    (hQ : 0 < p^2+2*g*p*q+q^2-(1-g^2)*h^2) :
    (∫⁻ t in S, sweptConeKernel g (R+h*t) (x+p*t) (y+q*t)) ≤
      ENNReal.ofReal ((Real.sqrt (p^2+2*g*p*q+q^2-(1-g^2)*h^2))⁻¹) *
        ENNReal.ofReal Real.pi := by
  let Q := p^2+2*g*p*q+q^2-(1-g^2)*h^2
  let A := (1-g^2)*R^2-x^2-2*g*x*y-y^2
  let B := 2*((1-g^2)*R*h-x*p-g*(x*q+y*p)-y*q)
  have hp : 0 < Q := hQ
  have he (t : ℝ) :
      (1-g^2)*(R+h*t)^2-(x+p*t)^2-2*g*(x+p*t)*(y+q*t)-(y+q*t)^2 =
        (A+B^2/(4*Q))-Q*(t-B/(2*Q))^2 := by
    field_simp [hp.ne']
    dsimp only [A,B,Q]
    ring
  calc
    _ ≤ ∫⁻ t : ℝ, sweptConeKernel g (R+h*t) (x+p*t) (y+q*t) := by
      first
      | exact lintegral_mono' Measure.restrict_le_self le_rfl
      | exact setLIntegral_le_lintegral _ _
      | gcongr; exact Measure.restrict_le_self
    _ ≤ _ := by
      unfold sweptConeKernel
      simp_rw [he]
      rw [sweptCone_line_integral _ _ _ hp]
      split_ifs
      · exact le_rfl
      · exact bot_le

theorem sweptCone_rectangle_mass (g R a b L W : ℝ) (hg : |g| < 1) (hR : 0 ≤ R)
    (hL : |a| + R ≤ L) (hW : |b| + W ≤ R) :
    (∫⁻ y in Ioo (-W) W, ∫⁻ x in Icc (-L) L, sweptConeKernel g R (x-a) (y-b)) =
      ENNReal.ofReal (2*W) * ENNReal.ofReal Real.pi := by
  calc
    _ = ∫⁻ _ : ℝ in Ioo (-W) W, ENNReal.ofReal Real.pi := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ Ioo (-W) W
      · simp only [indicator_of_mem hy]
        rw [sweptCone_clipped_marginal g R a (y-b) L hg hR hL]
        apply if_pos
        have hy' : |y| < W := abs_lt.mpr hy
        have ht := abs_add_le y (-b)
        rw [abs_neg] at ht
        change |y + -b| < R
        linarith only [hy',ht,hW]
      · simp only [indicator_of_notMem hy]
    _ = _ := by simp [Real.volume_Ioo,two_mul,mul_comm]
```
