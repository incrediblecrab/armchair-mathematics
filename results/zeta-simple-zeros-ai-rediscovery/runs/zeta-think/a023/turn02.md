```lean
namespace AffineMoment

open Filter Metric
open scoped Topology

noncomputable section

def unitLaplace (w : ℂ) : ℂ :=
  if w = 0 then 1 else (1 - Complex.exp (-w)) / w

def linearShiftMain (θ : ℝ) (z : ℂ × ℂ) : ℂ :=
  1 + (θ : ℂ)⁻¹ * (unitLaplace (z.1 + z.2) *
    (1 - (θ : ℂ) * (z.1 + z.2) / 2 + (θ : ℂ)^2 * z.1 * z.2 / 3))

set_option maxHeartbeats 1000000 in
theorem mixed_linearShiftMain_error (θ : ℝ) (hθ : θ ≠ 0)
    (E : ℂ × ℂ → ℂ) {R D : ℝ} (hR : 0 < R)
    (ha : ∀ x ∈ closedBall (-1 : ℂ) R, ∀ y ∈ closedBall (-1 : ℂ) R,
      AnalyticAt ℂ E (x, y))
    (he : ∀ x ∈ closedBall (-1 : ℂ) R, ∀ y ∈ closedBall (-1 : ℂ) R,
      ‖E (x, y)‖ ≤ D) :
    ‖ShiftCauchy.mixed (21 / 20) (fun z => linearShiftMain θ z + E z) (-1) (-1) -
      (c θ : ℂ)‖ ≤ D * (1 + ‖(21 / 20 : ℂ)‖ / R)^2 := by
  let t : ℂ := θ
  let a : ℂ := 21 / 20
  let r : ℂ := -1
  let e (s : ℂ) := Complex.exp (-s)
  let k₁ (s : ℂ) := e s / s - (1 - e s) / s^2
  let k₂ (s : ℂ) := -(e s) / s - 2 * e s / s^2 + 2 * (1 - e s) / s^3
  have de (s : ℂ) : HasDerivAt e (-(e s)) s := by
    simpa [e, Function.comp_def] using
      (Complex.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
  have dk (s : ℂ) (hs : s ≠ 0) : HasDerivAt unitLaplace (k₁ s) s := by
    have h : HasDerivAt (fun w : ℂ => (1 - e w) / w) (k₁ s) s := by
      convert ((hasDerivAt_const s (1 : ℂ)).sub (de s)).div (hasDerivAt_id s) hs using 1 <;>
        first | rfl | (dsimp [k₁]; field_simp [hs] <;> ring)
    apply h.congr_of_eventuallyEq
    have hn : ∀ᶠ w in 𝓝 s, w ≠ (0 : ℂ) :=
      (isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl.mem_nhds hs
    filter_upwards [hn] with w hw
    simp [unitLaplace, e, hw]
  have dk₁ (s : ℂ) (hs : s ≠ 0) : HasDerivAt k₁ (k₂ s) s := by
    convert ((de s).div (hasDerivAt_id s) hs).sub
      (((hasDerivAt_const s (1 : ℂ)).sub (de s)).div
        (hasDerivAt_pow 2 s) (pow_ne_zero 2 hs)) using 1 <;>
      first | rfl | (dsimp [k₂]; field_simp [hs] <;> ring)
  let B (x y : ℂ) := 1 - t * (x + y) / 2 + t^2 * x * y / 3
  let b (x : ℂ) := -t / 2 + t^2 * x / 3
  have dBy (x y : ℂ) : HasDerivAt (B x) (b x) y := by
    convert ((hasDerivAt_const y (1 : ℂ)).sub
      ((((hasDerivAt_id y).const_add x).const_mul t).div_const 2)).add
      (((hasDerivAt_id y).const_mul (t^2 * x)).div_const 3) using 1 <;>
      first | rfl | (dsimp [b]; ring)
  have dBx (x y : ℂ) : HasDerivAt (fun w => B w y) (b y) x := by
    have h : (fun w => B w y) = B y := by funext w; dsimp [B]; ring
    rw [h]
    exact dBy y x
  have db (x : ℂ) : HasDerivAt b (t^2 / 3) x := by
    simpa [b] using ((((hasDerivAt_id x).const_mul (t^2)).div_const 3).const_add (-t / 2))
  have dy (x : ℂ) (hx : x + r ≠ 0) :
      HasDerivAt (fun y => linearShiftMain θ (x, y))
        (t⁻¹ * (k₁ (x+r) * B x r + unitLaplace (x+r) * b x)) r := by
    have h : HasDerivAt (fun y : ℂ => unitLaplace (x+y)) (k₁ (x+r)) r := by
      simpa [Function.comp_def] using (dk _ hx).comp r ((hasDerivAt_id r).const_add x)
    convert (((h.mul (dBy x r)).const_mul (t⁻¹)).const_add (1 : ℂ)) using 1 <;>
      first | rfl | ring
  let G (x : ℂ) := 1 + t⁻¹ * ((unitLaplace (x+r) + a * k₁ (x+r)) * B x r +
    (a * unitLaplace (x+r)) * b x)
  have hrr : r + r ≠ 0 := by norm_num [r]
  have dshift {f : ℂ → ℂ} {v : ℂ} (h : HasDerivAt f v (r+r)) :
      HasDerivAt (fun x : ℂ => f (x+r)) v r := by
    have heq : (fun x : ℂ => f (x+r)) = (fun x => f (r+x)) := by
      funext x
      rw [add_comm x r]
    rw [heq]
    simpa [Function.comp_def] using h.comp r ((hasDerivAt_id r).const_add r)
  have hk := dshift (dk _ hrr)
  have hk₁ := dshift (dk₁ _ hrr)
  have dG : HasDerivAt G _ r :=
    ((((hk.add (hk₁.const_mul a)).mul (dBx r r)).add
      ((hk.const_mul a).mul (db r))).const_mul (t⁻¹)).const_add (1 : ℂ)
  have hmain : G r + a * deriv G r = (c θ : ℂ) := by
    have ht : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ
    rw [dG.deriv, c_exact hθ]
    push_cast
    norm_num [G, unitLaplace, k₁, k₂, e, B, b, r, t, a, Complex.ofReal_exp] <;>
      field_simp [ht] <;> ring
  let J (x : ℂ) := ShiftCauchy.affine a (fun y => E (x, y)) r
  let F (x : ℂ) := ShiftCauchy.affine a (fun y => linearShiftMain θ (x, y) + E (x, y)) r
  have hr : r ∈ closedBall r R := mem_closedBall_self hR.le
  have h₀ : AnalyticAt ℂ E (r, r) := ha r hr r hr
  have hv : AnalyticAt ℂ (fun x : ℂ => E (x, r)) r := by
    change AnalyticAt ℂ (E ∘ (fun x : ℂ => (x, r))) r
    apply AnalyticAt.comp
    · exact h₀
    · fun_prop
  have hc : AnalyticAt ℂ (fun _ : ℂ => a) r := analyticAt_const
  have hJ : DifferentiableAt ℂ J r :=
    (hv.add (hc.mul (ShiftCauchy.analytic_partial h₀))).differentiableAt
  have hn : ∀ᶠ x in 𝓝 r, x + r ≠ 0 := by
    have hcont : ContinuousAt (fun x : ℂ => x + r) r := continuousAt_id.add continuousAt_const
    exact hcont.tendsto.eventually
      ((isClosed_singleton : IsClosed ({0} : Set ℂ)).isOpen_compl.mem_nhds hrr)
  have hnear : F =ᶠ[𝓝 r] fun x => G x + J x := by
    filter_upwards [hn, ball_mem_nhds r hR] with x hx hball
    have hs : AnalyticAt ℂ (fun y : ℂ => E (x, y)) r := by
      change AnalyticAt ℂ (E ∘ (fun y : ℂ => (x, y))) r
      apply AnalyticAt.comp
      · exact ha x (ball_subset_closedBall hball) r hr
      · fun_prop
    have hd : deriv (fun y : ℂ => linearShiftMain θ (x, y) + E (x, y)) r =
        t⁻¹ * (k₁ (x+r) * B x r + unitLaplace (x+r) * b x) +
          deriv (fun y : ℂ => E (x, y)) r :=
      ((dy x hx).add hs.differentiableAt.hasDerivAt).deriv
    change ShiftCauchy.affine a (fun y => linearShiftMain θ (x, y) + E (x, y)) r = G x + J x
    rw [ShiftCauchy.affine, hd]
    change (1 + t⁻¹ * (unitLaplace (x+r) * B x r) + E (x, r)) + _ = _
    dsimp only [G, J, ShiftCauchy.affine]
    ring
  have dF := (dG.differentiableAt.hasDerivAt.add hJ.hasDerivAt).congr_of_eventuallyEq hnear
  change ‖(F r + a * deriv F r) - (c θ : ℂ)‖ ≤ _
  rw [hnear.self_of_nhds, dF.deriv, ← hmain]
  calc
    _ = ‖J r + a * deriv J r‖ := by congr 1 <;> ring
    _ ≤ _ := ShiftCauchy.mixed_bound a hR ha he

end
end AffineMoment
```
