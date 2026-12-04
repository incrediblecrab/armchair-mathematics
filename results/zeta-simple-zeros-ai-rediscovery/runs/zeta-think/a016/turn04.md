```lean
open MeasureTheory Set in
theorem PassingCenters.weighted_passing_measure
    {a b h B : ℝ} (hab : a ≤ b) (hh : 0 ≤ h)
    {A D W : ℝ → ℝ} (hA : Continuous A) (hW : IntervalIntegrable W volume a b)
    {G : Set ℝ} (hG : MeasurableSet G) (hGI : G ⊆ Ioc a b)
    (hw : ∀ t ∈ Ioc a b, W t ≤ B ∧ W t ≤ (D t)^2)
    (hpass : ∀ t ∈ Ioc a b, 0 < W t →
      4*h*(∫ v in t-h..t+h, (A v)^2) < (D t)^2 → t ∈ G) :
    (∫ t in a..b, W t) ≤ B * (volume G).toReal +
      8*h^2 * ∫ v in a-h..b+h, (A v)^2 := by
  let f := fun v : ℝ => (A v)^2
  have hf : Continuous f := hA.pow 2
  let P := fun t : ℝ => ∫ v in 0..t, f v
  have hP (x y : ℝ) : (∫ v in x..y, f v) = P y - P x := by
    have hadj : (∫ v in 0..x, f v) + (∫ v in x..y, f v) = ∫ v in 0..y, f v :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 x) (hf.intervalIntegrable x y)
    dsimp only [P]
    linarith only [hadj]
  have hm : Monotone P := by
    intro x y hxy
    apply sub_nonneg.mp
    rw [← hP x y]
    exact intervalIntegral.integral_nonneg hxy (fun v _ => sq_nonneg (A v))
  have monoInt {p : ℝ → ℝ} (hp : Monotone p) (x y : ℝ) :
      IntervalIntegrable p volume x y := by
    have ho : MonotoneOn p (uIcc x y) := fun _ _ _ _ hle => hp hle
    first
    | exact ho.intervalIntegrable
    | exact hp.intervalIntegrable x y
    | exact hp.intervalIntegrable
    | exact?
  let E := fun t : ℝ => ∫ v in t-h..t+h, f v
  have heq : E = fun t => P (t+h) - P (t-h) := funext fun t => hP _ _
  have hplus : IntervalIntegrable (fun t => P (t+h)) volume a b := by
    apply monoInt (p := fun t => P (t+h))
    intro x y hxy
    exact hm (by linarith only [hxy] : x+h ≤ y+h)
  have hminus : IntervalIntegrable (fun t => P (t-h)) volume a b := by
    apply monoInt (p := fun t => P (t-h))
    intro x y hxy
    exact hm (by linarith only [hxy] : x-h ≤ y-h)
  have hE : IntervalIntegrable E volume a b := by
    rw [heq]
    exact hplus.sub hminus
  have hEn (t : ℝ) : 0 ≤ E t :=
    intervalIntegral.integral_nonneg (by linarith only [hh] : t-h ≤ t+h)
      (fun v _ => sq_nonneg (A v))
  have hconv : (∫ t in a..b, E t) ≤ 2*h*(∫ v in a-h..b+h, f v) := by
    have hshift (c : ℝ) : (∫ t in a..b, P (t+c)) = ∫ t in a+c..b+c, P t := by
      first | apply intervalIntegral.integral_comp_add_right | exact?
    have hshift' : (∫ t in a..b, P (t-h)) = ∫ t in a-h..b-h, P t := by
      simpa only [sub_eq_add_neg] using hshift (-h)
    have hprim (x y : ℝ) : (∫ t in x..y, P t) =
        (∫ t in 0..y, P t) - ∫ t in 0..x, P t := by
      linarith only [intervalIntegral.integral_add_adjacent_intervals
        (monoInt hm 0 x) (monoInt hm x y)]
    have hr : (∫ t in b-h..b+h, P t) ≤ 2*h*P (b+h) := by
      calc
        _ ≤ ∫ _ in b-h..b+h, P (b+h) :=
          intervalIntegral.integral_mono_on (by linarith) (monoInt hm _ _)
            intervalIntegrable_const (fun t ht => hm ht.2)
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hl : 2*h*P (a-h) ≤ ∫ t in a-h..a+h, P t := by
      calc
        _ = ∫ _ in a-h..a+h, P (a-h) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ _ := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (monoInt hm _ _) (fun t ht => hm ht.1)
    rw [heq, intervalIntegral.integral_sub hplus hminus, hshift, hshift']
    calc
      _ = (∫ t in b-h..b+h, P t) - ∫ t in a-h..a+h, P t := by
        rw [hprim (a+h) (b+h), hprim (a-h) (b-h), hprim (b-h) (b+h), hprim (a-h) (a+h)]
        ring
      _ ≤ 2*h*P (b+h) - 2*h*P (a-h) := sub_le_sub hr hl
      _ = _ := by rw [hP (a-h) (b+h)]; ring
  let K := G.indicator (fun _ : ℝ => B)
  have hK : IntervalIntegrable K volume a b := by
    have hc : IntervalIntegrable (fun _ : ℝ => B) volume a b := intervalIntegrable_const
    constructor
    · exact (show Integrable (fun _ : ℝ => B) (volume.restrict (Ioc a b)) from hc.1).indicator hG
    · exact (show Integrable (fun _ : ℝ => B) (volume.restrict (Ioc b a)) from hc.2).indicator hG
  have hKval : (∫ t in a..b, K t) = B * (volume G).toReal := by
    dsimp only [K]
    rw [intervalIntegral.integral_of_le hab, integral_indicator hG,
      Measure.restrict_restrict hG, inter_eq_left.mpr hGI, setIntegral_const]
    exact mul_comm _ _
  have hCE : IntervalIntegrable (fun t => 4*h*E t) volume a b := hE.const_mul _
  have hcomp (t : ℝ) (ht : t ∈ Ioc a b) : W t ≤ K t + 4*h*E t := by
    have hn := mul_nonneg (show 0 ≤ 4*h by positivity) (hEn t)
    by_cases hg : t ∈ G
    · simpa only [K, indicator_of_mem hg] using (hw t ht).1.trans (le_add_of_nonneg_right hn)
    · rw [show K t = 0 from indicator_of_notMem hg _, zero_add]
      by_cases hw0 : W t ≤ 0
      · exact hw0.trans hn
      · exact (hw t ht).2.trans (le_of_not_gt fun hc => hg (hpass t ht (lt_of_not_ge hw0) hc))
  calc
    _ ≤ ∫ t in a..b, K t + 4*h*E t := by
      simp only [intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_on hW.1 (hK.add hCE).1 measurableSet_Ioc hcomp
    _ = B * (volume G).toReal + (4*h)*(∫ t in a..b, E t) := by
      rw [intervalIntegral.integral_add hK hCE, hKval, intervalIntegral.integral_const_mul]
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ (4*h)*(2*h*(∫ v in a-h..b+h, f v)) :=
          mul_le_mul_of_nonneg_left hconv (by positivity)
        _ = _ := by dsimp only [f]; ring
```
