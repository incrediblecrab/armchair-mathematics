```lean
theorem twoBand_chord_integral {l r A : ℝ} (hlr : l < r) (hA : 0 < A) :
    let g := fun x : ℝ => (Real.sqrt (A*(x-l)*(r-x)))⁻¹
    Integrable g ∧ (∫ x : ℝ, g x) = Real.pi / Real.sqrt A := by
  intro g
  let u := fun x : ℝ => (2*x-(r+l))/(r-l)
  let f := fun x : ℝ => Real.arcsin (u x) / Real.sqrt A
  have hz : 0 < r-l := sub_pos.mpr hlr
  have hp : 0 < 2/(r-l) := div_pos (by norm_num) hz
  have hu (x : ℝ) : HasDerivAt u (2/(r-l)) x := by
    simpa [u] using ((((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (r+l)).div_const (r-l))
  have hs (x : ℝ) : 1-(u x)^2 = (2/(r-l))^2*((x-l)*(r-x)) := by
    dsimp [u]
    field_simp [hz.ne'] <;> ring
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hf : Continuous f := (Real.continuous_arcsin.comp huc).div_const _
  have hd (x : ℝ) (hx : x ∈ Ioo l r) : HasDerivAt f (g x) x := by
    have h₁ : -1 < u x := by
      apply (lt_div_iff₀ hz).2
      linarith only [hx.1]
    have h₂ : u x < 1 := by
      apply (div_lt_iff₀ hz).2
      linarith only [hx.2]
    have hm := mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    have he : (1 / Real.sqrt (1-(u x)^2) * (2/(r-l))) / Real.sqrt A = g x := by
      dsimp only [g]
      rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le,
        mul_assoc A, Real.sqrt_mul hA.le]
      field_simp [hz.ne', (Real.sqrt_pos.mpr hm).ne', (Real.sqrt_pos.mpr hA).ne'] <;> ring
    rw [← he]
    exact ((Real.hasDerivAt_arcsin h₁.ne' h₂.ne).comp x (hu x)).div_const _
  have hi : IntervalIntegrable g volume l r := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg hf.continuousOn
    · simpa only [min_eq_left hlr.le, max_eq_right hlr.le] using hd
    · intro x _
      exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hext : (Ioc l r).indicator g = g := by
    funext x
    by_cases hx : x ∈ Ioc l r
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      have hn : A*(x-l)*(r-x) ≤ 0 := by
        by_cases H : x ≤ l
        · exact mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hA.le (sub_nonpos.mpr H))
            (sub_nonneg.mpr (H.trans hlr.le))
        · have H' := lt_of_not_ge H
          have hrx : r < x := lt_of_not_ge (fun e => hx ⟨H',e⟩)
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hA.le (sub_nonneg.mpr H'.le))
            (sub_nonpos.mpr hrx.le)
      simp [g, Real.sqrt_eq_zero_of_nonpos hn]
  have ul : u l = -1 := by
    apply (div_eq_iff hz.ne').2
    ring
  have ur : u r = 1 := by
    apply (div_eq_iff hz.ne').2
    ring
  constructor
  · rw [← hext]
    exact (integrable_indicator_iff measurableSet_Ioc).2 hi.1
  calc
    (∫ x, g x) = ∫ x, (Ioc l r).indicator g x := by rw [hext]
    _ = ∫ x in Ioc l r, g x := integral_indicator measurableSet_Ioc
    _ = ∫ x in l..r, g x := (intervalIntegral.integral_of_le hlr.le).symm
    _ = f r - f l :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr.le hf.continuousOn hd hi
    _ = Real.pi / Real.sqrt A := by
      simp only [f, ur, ul, Real.arcsin_neg_one, Real.arcsin_one]
      ring

theorem twoBand_line_capacity (A b c : ℝ) (hA : 0 < A) :
    let g := fun t : ℝ => (Real.sqrt (c+b*t-A*t^2))⁻¹
    Integrable g ∧ (∫ t, g t) ≤ Real.pi / Real.sqrt A := by
  intro g
  let v := b/(2*A)
  have hv : 2*A*v = b := by dsimp [v]; field_simp
  let d := (c+A*v^2)/A
  have hD : A*d = c+A*v^2 := by dsimp [d]; field_simp
  have poly (t : ℝ) : c+b*t-A*t^2 = A*(d-(t-v)^2) := by
    linear_combination t*(-hv) - hD
  by_cases hd : 0 < d
  · let h := Real.sqrt d
    have hh : 0 < h := Real.sqrt_pos.mpr hd
    have hsq : h^2 = d := Real.sq_sqrt hd.le
    have hg : g = fun t : ℝ => (Real.sqrt (A*(t-(v-h))*((v+h)-t)))⁻¹ := by
      funext t
      dsimp only [g]
      rw [poly, ← hsq]
      congr 2
      ring
    rw [hg]
    obtain ⟨hi,he⟩ := twoBand_chord_integral (show v-h < v+h by linarith) hA
    exact ⟨hi,he.le⟩
  · have hg : g = fun _ => 0 := by
      funext t
      have hn : A*(d-(t-v)^2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith only [le_of_not_gt hd,sq_nonneg (t-v)])
      simp [g, poly, Real.sqrt_eq_zero_of_nonpos hn]
    rw [hg]
    exact ⟨integrable_zero _ _ _, by simp; positivity⟩
```
