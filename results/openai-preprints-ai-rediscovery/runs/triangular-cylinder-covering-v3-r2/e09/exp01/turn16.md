```lean
open scoped ENNReal

namespace BipyramidOverlap

noncomputable def tent (h k c R t : ℝ) : ℝ :=
  max (min (R - (t-c)/h) (R + (t-c)/k)) 0

private theorem scale_price (x w r : ℝ) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hcover : x ≤ w+r) :
    x^2 ≤ w + r^2 + (max (x-1/2) 0)^2 := by
  rcases le_total x (1/2) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    rcases le_total x r with hxr | hxr
    · nlinarith only [hw, mul_nonneg (sub_nonneg.mpr hxr) (show 0 ≤ x+r by linarith)]
    · have hprod := mul_le_mul_of_nonneg_left (show x+r ≤ 1 by linarith)
        (sub_nonneg.mpr hxr)
      nlinarith only [hprod, hcover]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith only [hcover, sq_nonneg (r-1/2)]

private theorem clip_scalar (u : ℝ) :
    max (max u 0 - 1/2) 0 = max (u-1/2) 0 := by
  rcases le_total 0 u with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, max_eq_right (show u-1/2 ≤ 0 by linarith)]
    norm_num

private theorem clip_tent (h k t : ℝ) :
    max (tent h k 0 1 t - 1/2) 0 = tent h k 0 (1/2) t := by
  let u := (t-0)/h
  let v := (t-0)/k
  change max (max (min (1-u) (1+v)) 0 - 1/2) 0 =
    max (min (1/2-u) (1/2+v)) 0
  rw [clip_scalar]
  rcases le_total (-u) v with H | H
  · rw [min_eq_left (show 1-u ≤ 1+v by linarith only [H]),
      min_eq_left (show 1/2-u ≤ 1/2+v by linarith only [H])]
    congr 1 <;> ring
  · rw [min_eq_right (show 1+v ≤ 1-u by linarith only [H]),
      min_eq_right (show 1/2+v ≤ 1/2-u by linarith only [H])]
    congr 1 <;> ring

set_option maxHeartbeats 1000000 in
theorem side_strips_leave_mass {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SFinite μ] (R : Set (X × ℝ)) (hR : MeasurableSet R) (hfin : (μ.prod volume) R ≠ ⊤)
    (h k : ℝ) (hhk : h+k=1)
    (hint : ∀ T : ℝ, 0 ≤ T → (∫ t : ℝ, (tent h k 0 T t)^2) = (h+k)*T^3/3)
    (w r : ℝ → ℝ) (hw : Integrable w volume)
    (hr : Integrable (fun t => (r t)^2) volume)
    (hwpos : ∀ t, 0 ≤ w t) (hcover : ∀ t, tent h k 0 1 t ≤ w t + r t)
    (hsection : ∀ t : ℝ, ENNReal.ofReal ((r t)^2/2) ≤
      μ ((fun x : X => (x,t)) ⁻¹' R)) :
    7/24 ≤ (∫ t, w t) + 2*(μ.prod volume).real R := by
  let A := fun t => tent h k 0 1 t
  let B := fun t => tent h k 0 (1/2) t
  have ha : (∫ t : ℝ, (A t)^2) = 1/3 := by
    simpa [A, hhk] using hint 1 (by norm_num)
  have hb : (∫ t : ℝ, (B t)^2) = 1/24 := by
    dsimp only [B]
    rw [hint _ (by norm_num), hhk]
    norm_num
  have hiA : Integrable (fun t : ℝ => (A t)^2) volume := by
    by_contra hn
    rw [integral_undef hn] at ha
    norm_num at ha
  have hiB : Integrable (fun t : ℝ => (B t)^2) volume := by
    by_contra hn
    rw [integral_undef hn] at hb
    norm_num at hb
  have hwr : Integrable (fun t => w t + (r t)^2) volume := hw.add hr
  have hall : Integrable (fun t => (w t + (r t)^2) + (B t)^2) volume := hwr.add hiB
  have hl := integral_mono hiA hall (fun t => by
    have H := scale_price (A t) (w t) (r t) (le_max_right _ _) (hwpos t) (hcover t)
    simpa only [A, B, clip_tent] using H)
  rw [ha, integral_add hwr hiB, integral_add hw hr, hb] at hl
  have hswap : MeasurePreserving (Prod.swap : ℝ × X → X × ℝ)
      (volume.prod μ) (μ.prod volume) := Measure.measurePreserving_swap
  have hn : ∀ᵐ t : ℝ ∂volume, 0 ≤ (r t)^2/2 :=
    Filter.Eventually.of_forall fun t => by positivity
  have hv : ENNReal.ofReal ((∫ t, (r t)^2)/2) ≤ (μ.prod volume) R := by
    calc
      _ = ∫⁻ t : ℝ, ENNReal.ofReal ((r t)^2/2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hr.div_const 2) hn, integral_div]
      _ ≤ ∫⁻ t : ℝ, μ (Prod.mk t ⁻¹' (Prod.swap ⁻¹' R)) := lintegral_mono hsection
      _ = (volume.prod μ) (Prod.swap ⁻¹' R) :=
        (Measure.prod_apply (hR.preimage hswap.measurable)).symm
      _ = _ := hswap.measure_preimage hR.nullMeasurableSet
  have hv' := ENNReal.toReal_mono hfin hv
  have hp : 0 ≤ ∫ t : ℝ, (r t)^2 := integral_nonneg fun _ => sq_nonneg _
  rw [ENNReal.toReal_ofReal (by positivity)] at hv'
  change (∫ t : ℝ, (r t)^2)/2 ≤ (μ.prod volume).real R at hv'
  linarith only [hl,hv']

end BipyramidOverlap
```
