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
    show 1-a+w = 1-(a + -w) by ring, show 1-b+w = 1-(b + -w) by ring,
    X_reflect]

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
        field_simp [h] <;> ring
    exact (hH.congr he).differentiableAt
  · have hdiv : AnalyticAt ℂ (fun x : ℂ => f x / x) z := (ha z).div analyticAt_id hz
    have hn : ∀ᶠ x in 𝓝 z, x ≠ 0 :=
      isClosed_singleton.isOpen_compl.mem_nhds (show z ∈ ({0} : Set ℂ)ᶜ from hz)
    exact (hdiv.congr (hn.mono fun _ hx => (gout hx).symm)).differentiableAt

private theorem point_ne {s : ℝ} (hs : 0 < s) (t : ℝ) : point s t ≠ 0 := by
  intro e
  exact hs.ne' (by simpa [point] using congrArg Complex.re e)

private theorem inverse_pair {s : ℝ} (hs : 0 < s) (t : ℝ) :
    (point s t)⁻¹ + (point s (-t))⁻¹ = ((2*s/(s^2+t^2) : ℝ) : ℂ) := by
  have hp : point s t * point s (-t) = (s : ℂ)^2 + (t : ℂ)^2 := by
    calc
      _ = (s : ℂ)^2 - (t : ℂ)^2 * I^2 := by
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
    have hd₁ := (den_pos hs t).ne'
    have hd₂ : 1 + (t/s)^2 ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
    convert ((Real.hasDerivAt_arctan (t/s)).comp t hv).const_mul (2 : ℝ) using 1 <;>
      first | rfl | (try dsimp; field_simp [hs.ne', hd₁, hd₂] <;> ring)
  have hc (t : ℝ) : HasDerivAt (fun v : ℝ => ((2 * Real.arctan (v/s) : ℝ) : ℂ))
      ((2*s/(s^2+t^2) : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hd t)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hc t)
    ((continuous_kernel hs).intervalIntegrable _ _), neg_div, Real.arctan_neg]
  push_cast
  ring

set_option maxHeartbeats 1600000 in
theorem finite_shifted_identity (a b : ℂ) {σ U : ℝ} (hσ : 0 < σ) (hU : 0 < U) :
    (∫ t in -U..U, B a b (point σ t) / point σ t) +
      (∫ t in -U..U, B (1-a) (1-b) (point σ t) / point σ t) =
    ((4 * Real.arctan (U/σ) : ℝ) : ℂ) * (X a * X b) +
      I * ((∫ x in -σ..σ, (B a b (point x (-U)) - X a * X b) / point x (-U)) -
           (∫ x in -σ..σ, (B a b (point x U) - X a * X b) / point x U)) := by
  let c := X a * X b
  obtain ⟨g, hg, hgo⟩ := divide_at_zero (f := fun z => B a b z - c)
    ((B_diff a b).sub differentiable_const) (by simp [B, c])
  have hgval {z : ℂ} (hz : z ≠ 0) : g z = (B a b z - c)/z := hgo z hz
  let side := fun y : ℝ => ∫ x in -σ..σ, (B a b (point x y) - c) / point x y
  have hedge (y : ℝ) (hy : y ≠ 0) :
      (∫ x in -σ..σ, g (point x y)) = side y := by
    apply intervalIntegral.integral_congr
    intro x _
    exact hgval (fun e => hy (by simpa [point] using congrArg Complex.im e))
  let R := ∫ t in -U..U, g (point σ t)
  let L := ∫ t in -U..U, g (point (-σ) t)
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    g (⟨-σ, -U⟩ : ℂ) (⟨σ, U⟩ : ℂ) hg.differentiableOn
  change (((∫ x in -σ..σ, g (point x (-U))) - (∫ x in -σ..σ, g (point x U))) +
    I • R) - I • L = 0 at he
  rw [hedge (-U) (neg_ne_zero.mpr hU.ne'), hedge U hU.ne'] at he
  simp only [smul_eq_mul] at he
  have hei : I*(R-L) = -(side (-U) - side U) := by linear_combination he
  have hrect : R-L = I*(side (-U) - side U) := by
    calc
      _ = (-I)*(I*(R-L)) := by rw [← mul_assoc, neg_mul, Complex.I_mul_I]; simp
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
        rw [intervalIntegral.integral_sub (((hV a b).add hK).intervalIntegrable _ _)
          (hP.intervalIntegrable _ _), intervalIntegral.integral_add
          ((hV a b).intervalIntegrable _ _) (hK.intervalIntegrable _ _),
          intervalIntegral.integral_mul_const, hrev]
        exact congrArg (fun q : ℂ =>
          ((∫ t in -U..U, V a b t) + ∫ t in -U..U, V (1-a) (1-b) t) - q*c)
          (poisson_segment hσ U)
  change (∫ t in -U..U, V a b t) + (∫ t in -U..U, V (1-a) (1-b) t) =
    ((4 * Real.arctan (U/σ) : ℝ) : ℂ) * c + I*(side (-U) - side U)
  exact (sub_eq_iff_eq_add.mp (hmain.symm.trans hrect)).trans (add_comm _ _)

end
end ShiftedZetaBox
```
