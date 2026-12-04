```lean
noncomputable def needleCDF (w x : ℝ) : ℝ := x / Real.sqrt (w^2+x^2)
noncomputable def needlePDF (w x : ℝ) : ℝ := w^2 / (Real.sqrt (w^2+x^2))^3

theorem needleCDF_deriv {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (needleCDF w) (needlePDF w x) x := by
  have hp : 0 < w^2 + x^2 := by positivity
  have H := (hasDerivAt_const x (w^2)).add ((hasDerivAt_id x).pow 2)
  change HasDerivAt (fun y : ℝ => w^2 + y^2) _ x at H
  have hq : HasDerivAt (fun y : ℝ => w^2 + y^2) (2*x) x := by
    convert H using 1 <;> norm_num
  have hd := (hasDerivAt_id x).div (hq.sqrt hp.ne') (Real.sqrt_pos.mpr hp).ne'
  change HasDerivAt (needleCDF w) _ x at hd
  convert hd using 1
  simp only [needlePDF, id_eq, one_mul]
  generalize he : Real.sqrt (w^2+x^2) = r
  have hr : 0 < r := he ▸ Real.sqrt_pos.mpr hp
  have hsq : w^2 = r^2 - x^2 := by rw [← he, Real.sq_sqrt hp.le]; ring
  rw [hsq]
  field_simp [hr.ne']

theorem needlePDF_decreasing {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hxy : x ≤ y) :
    needlePDF w y ≤ needlePDF w x := by
  have hp : 0 < Real.sqrt (w^2+x^2) := Real.sqrt_pos.mpr (by positivity)
  have he := Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ hx hxy 2) (w^2))
  exact div_le_div_of_nonneg_left (sq_nonneg w) (pow_pos hp 3)
    (pow_le_pow_left₀ hp.le he 3)

theorem needleCDF_tangent {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    needleCDF w y ≤ needleCDF w x + needlePDF w x * (y-x) := by
  let F (z : ℝ) := needleCDF w z - needlePDF w x * z
  have hd (z : ℝ) : HasDerivAt F (needlePDF w z - needlePDF w x) z := by
    have H := (needleCDF_deriv hw z).sub ((hasDerivAt_id z).const_mul (needlePDF w x))
    change HasDerivAt F _ z at H
    simpa only [mul_one] using H
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  have H : F y ≤ F x := by
    rcases le_total x y with h | h
    · have ha : AntitoneOn F (Ici x) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici (𝕜 := ℝ) x) hF.continuousOn
        · exact fun z _ => (hd z).differentiableAt.differentiableWithinAt
        · intro z hz
          have hz' : x ≤ z := interior_subset hz
          rw [(hd z).deriv]
          exact sub_nonpos.mpr (needlePDF_decreasing hw hx hz')
      exact ha (by simp : x ∈ Ici x) (show y ∈ Ici x from h) h
    · have hm : MonotoneOn F (Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hF.continuousOn
        · exact fun z _ => (hd z).differentiableAt.differentiableWithinAt
        · intro z hz
          have hz' : z ∈ Icc 0 x := interior_subset hz
          rw [(hd z).deriv]
          exact sub_nonneg.mpr (needlePDF_decreasing hw hz'.1 hz'.2)
      exact hm ⟨hy,h⟩ ⟨hx,le_rfl⟩ h
  dsimp only [F] at H
  linarith only [H]

theorem needleCDF_increment {w a b : ℝ} (hw : 0 < w) (ha : 0 ≤ a) (hb : a ≤ b) :
    needleCDF w b - needleCDF w a ≤ needleCDF w (b-a) := by
  have hba := sub_nonneg.mpr hb
  have hs (x : ℝ) : 0 < Real.sqrt (w^2+x^2) := Real.sqrt_pos.mpr (by positivity)
  have hm {x : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) :
      x / Real.sqrt (w^2+b^2) ≤ x / Real.sqrt (w^2+x^2) :=
    div_le_div_of_nonneg_left hx (hs x)
      (Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ hx hxb 2) (w^2)))
  have H := add_le_add (hm ha hb) (hm hba (by linarith : b-a ≤ b))
  rw [← add_div, show a+(b-a) = b by ring] at H
  unfold needleCDF
  linarith only [H]

theorem needle_asymmetric_window {w p q a b c d : ℝ} (hw : 0 < w)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q=1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    p*(needleCDF w b-needleCDF w a) + q*(needleCDF w d-needleCDF w c) ≤
      needleCDF w (p*(b-a)+q*(d-c)) := by
  let X := p*(b-a)+q*(d-c)
  have hX : 0 ≤ X := add_nonneg (mul_nonneg hp (sub_nonneg.mpr hab))
    (mul_nonneg hq (sub_nonneg.mpr hcd))
  have h₁ := needleCDF_tangent hw hX (sub_nonneg.mpr hab)
  have h₂ := needleCDF_tangent hw hX (sub_nonneg.mpr hcd)
  have H := add_le_add (mul_le_mul_of_nonneg_left h₁ hp)
    (mul_le_mul_of_nonneg_left h₂ hq)
  calc
    _ ≤ p*needleCDF w (b-a)+q*needleCDF w (d-c) :=
      add_le_add (mul_le_mul_of_nonneg_left (needleCDF_increment hw ha hab) hp)
        (mul_le_mul_of_nonneg_left (needleCDF_increment hw hc hcd) hq)
    _ ≤ _ := by
      refine H.trans (le_of_eq ?_)
      calc
        _ = (p+q)*needleCDF w X + needlePDF w X*(X-(p+q)*X) := by dsimp [X]; ring
        _ = _ := by rw [hs]; ring
```
