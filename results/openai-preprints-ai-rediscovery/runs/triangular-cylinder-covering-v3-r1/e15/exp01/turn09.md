```lean
noncomputable def needlePhi (w x : ℝ) : ℝ := x / Real.sqrt (w^2+x^2)
noncomputable def needleKernel (w x : ℝ) : ℝ := w^2 / (Real.sqrt (w^2+x^2))^3

private theorem needle_sq_deriv (w x : ℝ) :
    HasDerivAt (fun y : ℝ => w^2+y^2) (2*x) x := by
  have H := (hasDerivAt_const x (w^2)).add ((hasDerivAt_id x).pow 2)
  change HasDerivAt (fun y : ℝ => w^2+y^2) _ x at H
  convert H using 1 <;> norm_num

theorem needlePhi_derivative {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (needlePhi w) (needleKernel w x) x := by
  have hp : 0 < w^2+x^2 := by positivity
  have hd := (hasDerivAt_id x).div ((needle_sq_deriv w x).sqrt hp.ne')
    (Real.sqrt_pos.mpr hp).ne'
  change HasDerivAt (needlePhi w) _ x at hd
  convert hd using 1
  simp only [needleKernel, id_eq, one_mul]
  generalize he : Real.sqrt (w^2+x^2) = r
  have hr : 0 < r := he ▸ Real.sqrt_pos.mpr hp
  have hsq : w^2 = r^2-x^2 := by rw [← he, Real.sq_sqrt hp.le]; ring
  rw [hsq]
  field_simp [hr.ne']

theorem needleArsinh_derivative {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.arsinh (y/w)) (1 / Real.sqrt (w^2+x^2)) x := by
  have hp : 0 < w^2+x^2 := by positivity
  have he : (Real.sqrt (w^2+x^2)/w)^2 = 1+(x/w)^2 := by
    rw [div_pow, Real.sq_sqrt hp.le, div_pow]
    field_simp [hw.ne'] <;> ring
  have hroot : Real.sqrt (1+(x/w)^2) = Real.sqrt (w^2+x^2)/w := by
    rw [← he, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hw.le)]
  have H := (Real.hasDerivAt_arsinh (x/w)).comp x ((hasDerivAt_id x).div_const w)
  change HasDerivAt (fun y : ℝ => Real.arsinh (y/w)) _ x at H
  convert H using 1
  rw [hroot]
  field_simp [hw.ne', (Real.sqrt_pos.mpr hp).ne']

theorem needle_quadratic_profile_integral {w : ℝ} (hw : 0 < w) (a b : ℝ) :
    (∫ x : ℝ in 0..1, (a+b*x) * needlePhi w x) =
      a*(Real.sqrt (w^2+1)-w) +
        b/2*(Real.sqrt (w^2+1) - w^2*Real.arsinh (1/w)) := by
  let F (x : ℝ) := a*Real.sqrt (w^2+x^2) +
    b/2*(x*Real.sqrt (w^2+x^2) - w^2*Real.arsinh (x/w))
  have hd (x : ℝ) : HasDerivAt F ((a+b*x)*needlePhi w x) x := by
    have hp : 0 < w^2+x^2 := by positivity
    have h := (needle_sq_deriv w x).sqrt hp.ne'
    have H := (h.const_mul a).add
      ((((hasDerivAt_id x).mul h).sub ((needleArsinh_derivative hw x).const_mul (w^2))).const_mul (b/2))
    change HasDerivAt F _ x at H
    convert H using 1
    simp only [needlePhi, id_eq, one_mul]
    generalize he : Real.sqrt (w^2+x^2) = r
    have hr : 0 < r := he ▸ Real.sqrt_pos.mpr hp
    have hs : w^2 = r^2-x^2 := by rw [← he, Real.sq_sqrt hp.le]; ring
    rw [hs]
    field_simp [hr.ne'] <;> ring
  have hPhi : Continuous (needlePhi w) :=
    continuous_iff_continuousAt.mpr fun x => (needlePhi_derivative hw x).continuousAt
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ => hd x)
    (((continuous_const.add (continuous_const.mul continuous_id)).mul hPhi).intervalIntegrable 0 1)
  simp [F, Real.sqrt_sq hw.le] at H
  rw [H, one_div]
  ring

theorem needle_profile_mass {w : ℝ} (hw : 0 < w) (c : ℝ) :
    (∫ x : ℝ in 0..1, (1-c*x+(c-1)*x^2) * needleKernel w x) =
      Real.sqrt (w^2+1) - c*w + (c-1)*w^2*Real.arsinh (1/w) := by
  let p (x : ℝ) := 1-c*x+(c-1)*x^2
  let g (x : ℝ) := (c+2*(1-c)*x) * needlePhi w x
  let k (x : ℝ) := p x * needleKernel w x
  have hp (x : ℝ) : HasDerivAt p (-c+2*(c-1)*x) x := by
    have H := ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).const_mul c)).add
      (((hasDerivAt_id x).pow 2).const_mul (c-1))
    change HasDerivAt p _ x at H
    convert H using 1 <;> simp only [id_eq] <;> ring
  have hd (x : ℝ) : HasDerivAt (fun z => p z * needlePhi w z) (k x - g x) x := by
    have H := (hp x).mul (needlePhi_derivative hw x)
    change HasDerivAt (fun z => p z * needlePhi w z) _ x at H
    convert H using 1 <;> dsimp only [k,g] <;> ring
  have hK : Continuous (needleKernel w) := by
    have hq : Continuous (fun x : ℝ => w^2+x^2) :=
      continuous_const.add (continuous_id.pow 2)
    exact continuous_const.div ((Real.continuous_sqrt.comp hq).pow 3)
      (fun x => pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity : 0 < w^2+x^2)).ne')
  have hk : Continuous k :=
    (continuous_iff_continuousAt.mpr fun x => (hp x).continuousAt).mul hK
  have hg : Continuous g := (continuous_const.add (continuous_const.mul continuous_id)).mul
    (continuous_iff_continuousAt.mpr fun x => (needlePhi_derivative hw x).continuousAt)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ => hd x) ((hk.sub hg).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_sub (hk.intervalIntegrable 0 1) (hg.intervalIntegrable 0 1)] at H
  have he : p 1 = 0 := by dsimp [p]; ring
  simp only [he, zero_mul, show needlePhi w 0 = 0 by simp [needlePhi],
    mul_zero, sub_zero, sub_eq_zero] at H
  change (∫ x : ℝ in 0..1, k x) = _
  rw [H]
  dsimp only [g]
  rw [needle_quadratic_profile_integral hw]
  ring

theorem needle_cone_profile_mass {w : ℝ} (hw : 0 < w) :
    (∫ x : ℝ in 0..1, (1-x)^2 * needleKernel w x) =
      Real.sqrt (w^2+1) - 2*w + w^2*Real.arsinh (1/w) := by
  convert needle_profile_mass hw 2 using 1
  · apply intervalIntegral.integral_congr
    intro x _
    ring
  · ring

theorem needle_parabolic_profile_mass {w : ℝ} (hw : 0 < w) :
    (∫ x : ℝ in 0..1, (1-x^2) * needleKernel w x) =
      Real.sqrt (w^2+1) - w^2*Real.arsinh (1/w) := by
  simpa only [zero_mul, sub_zero, zero_sub, neg_one_mul, neg_mul, one_mul,
    ← sub_eq_add_neg] using needle_profile_mass hw 0

theorem needle_tetrahedral_core {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    let Q := 1+b-a
    let m := b/Q
    let r := 2*(b-a)*min (1-a) b/Q
    let S := fun t : ℝ => (2*b*t-Q*t^2-a*b)/(b*(b-a)*(1-a))
    0 < r ∧ 2*(b-a)^2/Q ≤ r ∧ ∀ x ∈ Icc (-1:ℝ) 1,
      m+r*x/2 ∈ Icc a b ∧ 1-x^2 ≤ Q*S (m+r*x/2) ∧ Q*S (m+r*x/2) ≤ 1 := by
  intro Q m r S
  let n := b-a
  let k := min (1-a) b
  have hn : 0 < n := sub_pos.mpr hab
  have hn' : n ≤ 1 := by dsimp [n]; linarith
  have hQ : 0 < Q := by dsimp [Q]; linarith
  have hA : 0 < 1-a := sub_pos.mpr (hab.trans_le hb)
  have hB : 0 < b := ha.trans_lt hab
  have hk : 0 < k := lt_min hA hB
  have hka : k ≤ 1-a := min_le_left _ _
  have hkb : k ≤ b := min_le_right _ _
  have hnk : n ≤ k := le_min (by dsimp [n]; linarith) (by dsimp [n]; linarith)
  have hden : 0 < b*n*(1-a) := mul_pos (mul_pos hB hn) hA
  have he (t : ℝ) : Q*S t = 1-(Q*t-b)^2/(b*n*(1-a)) := by
    change Q*((2*b*t-Q*t^2-a*b)/(b*n*(1-a))) = _
    rw [← mul_div_assoc, eq_sub_iff_add_eq, ← add_div, div_eq_iff hden.ne']
    dsimp [Q,n]
    ring
  have hkk : n*k^2 ≤ b*(1-a) := calc
    _ ≤ 1*k^2 := mul_le_mul_of_nonneg_right hn' (sq_nonneg k)
    _ = k*k := by ring
    _ ≤ _ := mul_le_mul hkb hka hk.le hB.le
  refine ⟨show 0 < 2*n*k/Q by positivity, ?_, ?_⟩
  · change 2*n^2/Q ≤ 2*n*k/Q
    apply div_le_div_of_nonneg_right _ hQ.le
    nlinarith only [mul_le_mul_of_nonneg_left hnk hn.le]
  · intro x hx
    let t := m+r*x/2
    have ht : Q*t-b = n*k*x := by
      change Q*(b/Q+(2*n*k/Q)*x/2)-b = n*k*x
      field_simp [hQ.ne'] <;> ring
    have h₁ : Q*a = b-n*(1-a) := by dsimp [Q,n]; ring
    have h₂ : Q*b = b+n*b := by dsimp [Q,n]; ring
    change t ∈ Icc a b ∧ 1-x^2 ≤ Q*S t ∧ Q*S t ≤ 1
    constructor
    · constructor
      · by_contra! hbad
        nlinarith only [mul_lt_mul_of_pos_left hbad hQ, h₁, ht,
          mul_le_mul_of_nonneg_left hx.1 (mul_nonneg hn.le hk.le),
          mul_le_mul_of_nonneg_left hka hn.le]
      · by_contra! hbad
        nlinarith only [mul_lt_mul_of_pos_left hbad hQ, h₂, ht,
          mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hn.le hk.le),
          mul_le_mul_of_nonneg_left hkb hn.le]
    · have hnum : (n*k*x)^2 ≤ x^2*(b*n*(1-a)) := by
        nlinarith only [mul_le_mul_of_nonneg_right hkk (mul_nonneg hn.le (sq_nonneg x))]
      rw [he,ht]
      exact ⟨sub_le_sub_left ((div_le_iff₀ hden).mpr hnum) 1,
        sub_le_self _ (div_nonneg (sq_nonneg _) hden.le)⟩
```
