```lean
namespace ShiftedZetaBox

open Complex MeasureTheory GaussianHeight Filter Topology

noncomputable section

def X (s : ℂ) : ℂ := 1 + s * (s - 1) * completedRiemannZeta₀ s

def B (a b w : ℂ) : ℂ := Complex.exp (w ^ 2) * X (a + w) * X (b + w)

private theorem X_reflect (s : ℂ) : X (1 - s) = X s := by
  unfold X
  rw [completedRiemannZeta₀_one_sub]
  ring

private theorem B_neg (a b w : ℂ) : B a b (-w) = B (1-a) (1-b) w := by
  simp only [B, show (-w)^2 = w^2 by ring,
    show 1-a+w = 1-(a + -w) by ring, show 1-b+w = 1-(b + -w) by ring, X_reflect]

private theorem B_diff (a b : ℂ) : Differentiable ℂ (B a b) := by
  have h : Differentiable ℂ completedRiemannZeta₀ := differentiable_completedZeta₀
  unfold B X
  fun_prop

private theorem divide_at_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h₀ : f 0 = 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z ≠ 0, g z = f z / z := by
  have ha (z : ℂ) : AnalyticAt ℂ f z :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr (Eventually.of_forall hf)
  have hlocal : ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), f z = z * H z := by
    by_cases ht : analyticOrderAt f 0 = ⊤
    · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
      filter_upwards [analyticOrderAt_eq_top.mp ht] with z hz
      simpa only [mul_zero] using hz
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℕ∞) = analyticOrderAt f 0 :=
        WithTop.ne_top_iff_exists.mp ht
      cases n with
      | zero =>
        have he : analyticOrderAt f 0 = 0 := by simpa using hn.symm
        exact False.elim ((analyticOrderAt_eq_zero.mp he).elim
          (fun h => h (ha 0)) (fun h => h h₀))
      | succ k =>
        obtain ⟨A, hA, _, hfac⟩ := (ha 0).analyticOrderAt_eq_natCast.mp hn.symm
        refine ⟨fun z => z^k * A z, (analyticAt_id.pow k).mul hA, ?_⟩
        filter_upwards [hfac] with z hz
        simpa [smul_eq_mul, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hz
  obtain ⟨H, hH, hfac⟩ := hlocal
  let g := fun z : ℂ => if z = 0 then H 0 else f z / z
  have gout {z : ℂ} (hz : z ≠ 0) : g z = f z / z := if_neg hz
  refine ⟨g, ?_, fun _ hz => gout hz⟩
  intro z
  by_cases hz : z = 0
  · subst z
    have he : H =ᶠ[𝓝 0] g := by
      filter_upwards [hfac] with x hx
      by_cases h : x = 0
      · simp [g, h]
      · rw [gout h, hx]
        field_simp [h]
    exact (hH.congr he).differentiableAt
  · have hdiv : AnalyticAt ℂ (fun x : ℂ => f x / x) z := (ha z).div analyticAt_id hz
    have hn : ∀ᶠ x in 𝓝 z, x ≠ 0 :=
      isClosed_singleton.isOpen_compl.mem_nhds (show z ∈ ({0} : Set ℂ)ᶜ from hz)
    exact (hdiv.congr (hn.mono fun _ hx => (gout hx).symm)).differentiableAt

private theorem point_ne {s : ℝ} (hs : 0 < s) (t : ℝ) : point s t ≠ 0 := by
  intro e
  exact hs.ne' (by simpa [point] using congrArg Complex.re e)

private theorem point_ne_im {y : ℝ} (hy : y ≠ 0) (x : ℝ) : point x y ≠ 0 := by
  intro e
  exact hy (by simpa [point] using congrArg Complex.im e)

private theorem inverse_pair {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (point s t)⁻¹ + (point s (-t))⁻¹ = ((2*s/(s^2+t^2) : ℝ) : ℂ) := by
  have hp : point s t * point s (-t) = (s : ℂ)^2 + (t : ℂ)^2 := by
    calc
      _ = (s : ℂ)^2 - (t : ℂ)^2 * Complex.I^2 := by
        simp only [point, Complex.ofReal_neg]
        ring
      _ = _ := by rw [Complex.I_sq]; ring
  push_cast
  rw [← hp]
  field_simp [point_ne hs t, point_ne hs (-t)] <;> simp [point] <;> ring

private theorem den_pos {s : ℝ} (hs : 0 < s) (t : ℝ) : 0 < s^2 + t^2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) (sq_nonneg t)

private theorem continuous_kernel {s : ℝ} (hs : 0 < s) :
    Continuous (fun t : ℝ => ((2*s/(s^2+t^2) : ℝ) : ℂ)) := by
  have hd : Continuous (fun t : ℝ => s^2 + t^2) := continuous_const.add (continuous_id.pow 2)
  have hc : Continuous (fun t : ℝ => 2*s/(s^2+t^2)) :=
    continuous_const.div hd (fun t => (den_pos hs t).ne')
  exact Complex.continuous_ofReal.comp hc

private theorem poisson_segment {s : ℝ} (hs : 0 < s) (U : ℝ) :
    (∫ t in -U..U, ((2*s/(s^2+t^2) : ℝ) : ℂ)) =
      ((4 * Real.arctan (U/s) : ℝ) : ℂ) := by
  have hd (t : ℝ) : HasDerivAt (fun v : ℝ => 2 * Real.arctan (v/s))
      (2*s/(s^2+t^2)) t := by
    have hv : HasDerivAt (fun v : ℝ => v/s) (1/s) t := (hasDerivAt_id t).div_const s
    have hk : 1 + (t/s)^2 = (s^2+t^2)/s^2 := by
      field_simp [hs.ne'] <;> ring
    have hi : 1/(1 + (t/s)^2) = s^2/(s^2+t^2) := by
      rw [hk]
      simp [div_eq_mul_inv, mul_comm]
    have he : 2*s/(s^2+t^2) = 2 * (1/(1+(t/s)^2) * (1/s)) := by
      rw [hi]
      field_simp [hs.ne', (den_pos hs t).ne'] <;> ring
    rw [he]
    exact ((Real.hasDerivAt_arctan (t/s)).comp t hv).const_mul (2 : ℝ)
  have hc (t : ℝ) : HasDerivAt (fun v : ℝ => ((2 * Real.arctan (v/s) : ℝ) : ℂ))
      ((2*s/(s^2+t^2) : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hc t)
    ((continuous_kernel hs).intervalIntegrable _ _), neg_div, Real.arctan_neg]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
private theorem subtracted_identity (a b : ℂ) {σ U : ℝ} (hσ : 0 < σ) (hU : 0 < U) :
    (∫ t in -U..U, B a b (point σ t) / point σ t) +
      (∫ t in -U..U, B (1-a) (1-b) (point σ t) / point σ t) =
    ((4 * Real.arctan (U/σ) : ℝ) : ℂ) * (X a * X b) +
      Complex.I * ((∫ x in -σ..σ, (B a b (point x (-U)) - X a * X b) / point x (-U)) -
           (∫ x in -σ..σ, (B a b (point x U) - X a * X b) / point x U)) := by
  let c := X a * X b
  obtain ⟨g, hg, hgo⟩ := divide_at_zero (f := fun z => B a b z - c)
    ((B_diff a b).sub (differentiable_const c)) (by simp [B, c])
  have hgval {z : ℂ} (hz : z ≠ 0) : g z = (B a b z - c)/z := hgo z hz
  let side := fun y : ℝ => ∫ x in -σ..σ, (B a b (point x y) - c) / point x y
  have hedge (y : ℝ) (hy : y ≠ 0) :
      (∫ x in -σ..σ, g (point x y)) = side y :=
    intervalIntegral.integral_congr (fun x _ => hgval (point_ne_im hy x))
  let R := ∫ t in -U..U, g (point σ t)
  let L := ∫ t in -U..U, g (point (-σ) t)
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    g (⟨-σ, -U⟩ : ℂ) (⟨σ, U⟩ : ℂ) hg.differentiableOn
  change (((∫ x in -σ..σ, g (point x (-U))) - (∫ x in -σ..σ, g (point x U))) +
    Complex.I • R) - Complex.I • L = 0 at he
  rw [hedge (-U) (neg_ne_zero.mpr hU.ne'), hedge U hU.ne'] at he
  simp only [smul_eq_mul] at he
  have hei : Complex.I*(R-L) = -(side (-U) - side U) := by linear_combination he
  have hrect : R-L = Complex.I*(side (-U) - side U) := by
    calc
      _ = (-Complex.I)*(Complex.I*(R-L)) := by rw [← mul_assoc, neg_mul, Complex.I_mul_I]; simp
      _ = _ := by rw [hei]; ring
  let V := fun p q : ℂ => fun t : ℝ => B p q (point σ t) / point σ t
  let P := fun t : ℝ => 2*σ/(σ^2+t^2)
  have hneg (t : ℝ) : point (-σ) t = -point σ (-t) := by simp [point] <;> ring
  have hsplit (t : ℝ) : g (point σ t) - g (point (-σ) t) =
      (V a b t + V (1-a) (1-b) (-t)) - (P t : ℂ)*c := by
    rw [hgval (point_ne hσ t), hgval (z := point (-σ) t)
      (by rw [hneg]; exact neg_ne_zero.mpr (point_ne hσ (-t))), hneg, B_neg]
    dsimp only [P, V]
    rw [← inverse_pair hσ t]
    simp only [div_eq_mul_inv, inv_neg]
    ring
  have hpt (x : ℝ) : Continuous (fun t : ℝ => point x t) := by unfold point; fun_prop
  have hgi (x : ℝ) : Continuous (fun t : ℝ => g (point x t)) := hg.continuous.comp (hpt x)
  have hV (p q : ℂ) : Continuous (V p q) :=
    ((B_diff p q).continuous.comp (hpt σ)).div (hpt σ) (point_ne hσ)
  have hK : Continuous (fun t : ℝ => V (1-a) (1-b) (-t)) :=
    (hV (1-a) (1-b)).comp continuous_neg
  have hsum : Continuous (fun t : ℝ => V a b t + V (1-a) (1-b) (-t)) :=
    (hV a b).add hK
  have hP : Continuous (fun t : ℝ => (P t : ℂ)*c) :=
    (continuous_kernel hσ).mul continuous_const
  have hrev : (∫ t in -U..U, V (1-a) (1-b) (-t)) =
      ∫ t in -U..U, V (1-a) (1-b) t := by
    simp only [intervalIntegral.integral_comp_neg, neg_neg]
  have hmain : R - L =
      ((∫ t in -U..U, V a b t) + ∫ t in -U..U, V (1-a) (1-b) t) -
        ((4 * Real.arctan (U/σ) : ℝ) : ℂ) * c := by
    calc
      _ = ∫ t in -U..U, (g (point σ t) - g (point (-σ) t)) :=
        (intervalIntegral.integral_sub ((hgi σ).intervalIntegrable _ _)
          ((hgi (-σ)).intervalIntegrable _ _)).symm
      _ = ∫ t in -U..U, ((V a b t + V (1-a) (1-b) (-t)) - (P t : ℂ)*c) :=
        intervalIntegral.integral_congr (fun t _ => hsplit t)
      _ = _ := by
        rw [intervalIntegral.integral_sub (hsum.intervalIntegrable _ _) (hP.intervalIntegrable _ _),
          intervalIntegral.integral_add ((hV a b).intervalIntegrable _ _) (hK.intervalIntegrable _ _),
          intervalIntegral.integral_mul_const, hrev]
        exact congrArg (fun q : ℂ =>
          ((∫ t in -U..U, V a b t) + ∫ t in -U..U, V (1-a) (1-b) t) - q*c)
          (poisson_segment hσ U)
  exact (sub_eq_iff_eq_add.mp (hmain.symm.trans hrect)).trans (add_comm _ _)

private theorem horizontal_kernel {U : ℝ} (hU : 0 < U) (x : ℝ) :
    (point x (-U))⁻¹ - (point x U)⁻¹ = Complex.I * ((2*U/(U^2+x^2) : ℝ) : ℂ) := by
  have hp : point x (-U) * point x U = (U : ℂ)^2 + (x : ℂ)^2 := by
    calc
      _ = (x : ℂ)^2 - (U : ℂ)^2 * Complex.I^2 := by
        simp only [point, Complex.ofReal_neg]
        ring
      _ = _ := by rw [Complex.I_sq]; ring
  push_cast
  rw [← hp]
  field_simp [point_ne_im (neg_ne_zero.mpr hU.ne') x, point_ne_im hU.ne' x] <;>
    simp [point] <;> ring

/-- Finite direct-plus-dual identity. The residue coefficient is exactly `2π`;
both horizontal errors retain the Gaussian factor in `B`. -/
set_option maxHeartbeats 1600000 in
theorem finite_shifted_identity (a b : ℂ) {σ U : ℝ} (hσ : 0 < σ) (hU : 0 < U) :
    (∫ t in -U..U, B a b (point σ t) / point σ t) +
      (∫ t in -U..U, B (1-a) (1-b) (point σ t) / point σ t) =
    ((2 * Real.pi : ℝ) : ℂ) * (X a * X b) +
      Complex.I * ((∫ x in -σ..σ, B a b (point x (-U)) / point x (-U)) -
                   (∫ x in -σ..σ, B a b (point x U) / point x U)) := by
  let c := X a * X b
  let side := fun y : ℝ => ∫ x in -σ..σ, (B a b (point x y) - c) / point x y
  let raw := fun y : ℝ => ∫ x in -σ..σ, B a b (point x y) / point x y
  let pole := fun y : ℝ => ∫ x in -σ..σ, (point x y)⁻¹
  have hpt (y : ℝ) : Continuous (fun x : ℝ => point x y) := by unfold point; fun_prop
  have hi (y : ℝ) (hy : y ≠ 0) : Continuous (fun x : ℝ => (point x y)⁻¹) :=
    (hpt y).inv₀ (point_ne_im hy)
  have hedge (y : ℝ) (hy : y ≠ 0) : side y = raw y - pole y * c := by
    have h₁ : Continuous (fun x : ℝ => B a b (point x y) / point x y) :=
      ((B_diff a b).continuous.comp (hpt y)).div (hpt y) (point_ne_im hy)
    have h₂ : Continuous (fun x : ℝ => (point x y)⁻¹ * c) := (hi y hy).mul continuous_const
    calc
      _ = ∫ x in -σ..σ, (B a b (point x y) / point x y - (point x y)⁻¹ * c) := by
        apply intervalIntegral.integral_congr
        intro x _
        change (B a b (point x y) - c) / point x y = _
        rw [sub_div, div_eq_mul_inv c, mul_comm c]
      _ = _ := by
        rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
          intervalIntegral.integral_mul_const]
  have hm := neg_ne_zero.mpr hU.ne'
  have hp : pole (-U) - pole U = Complex.I * ((4 * Real.arctan (σ/U) : ℝ) : ℂ) := by
    calc
      _ = ∫ x in -σ..σ, ((point x (-U))⁻¹ - (point x U)⁻¹) :=
        (intervalIntegral.integral_sub ((hi (-U) hm).intervalIntegrable _ _)
          ((hi U hU.ne').intervalIntegrable _ _)).symm
      _ = ∫ x in -σ..σ, Complex.I * ((2*U/(U^2+x^2) : ℝ) : ℂ) :=
        intervalIntegral.integral_congr (fun x _ => horizontal_kernel hU x)
      _ = _ := by rw [intervalIntegral.integral_const_mul, poisson_segment hU σ]
  have hp' : Complex.I * (pole (-U) - pole U) = -((4 * Real.arctan (σ/U) : ℝ) : ℂ) := by
    rw [hp, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hangle : Real.arctan ((U/σ)⁻¹) = Real.pi/2 - Real.arctan (U/σ) := by
    first | exact Real.arctan_inv_of_pos (div_pos hU hσ) | exact?
  rw [show (U/σ)⁻¹ = σ/U by simp [div_eq_mul_inv, mul_comm]] at hangle
  have hcoef : ((4 * Real.arctan (U/σ) : ℝ) : ℂ) + ((4 * Real.arctan (σ/U) : ℝ) : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add]
    exact congrArg Complex.ofReal (by linarith only [hangle])
  calc
    _ = ((4 * Real.arctan (U/σ) : ℝ) : ℂ)*c + Complex.I*(side (-U) - side U) :=
      subtracted_identity a b hσ hU
    _ = ((4 * Real.arctan (U/σ) : ℝ) : ℂ)*c + Complex.I*(raw (-U) - raw U) -
        (Complex.I*(pole (-U) - pole U))*c := by
      rw [hedge (-U) hm, hedge U hU.ne']
      ring
    _ = _ := by
      change _ = ((2 * Real.pi : ℝ) : ℂ)*c + Complex.I*(raw (-U) - raw U)
      rw [hp', ← hcoef]
      ring

end
end ShiftedZetaBox
```
