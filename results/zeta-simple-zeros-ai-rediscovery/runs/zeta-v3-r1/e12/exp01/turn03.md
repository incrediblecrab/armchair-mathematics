```lean
namespace ShiftCauchy

open Filter Metric
open scoped Topology

noncomputable section

def affine (a : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := f z + a * deriv f z

def mixed (a : ℂ) (F : ℂ × ℂ → ℂ) (z w : ℂ) : ℂ :=
  affine a (fun x => affine a (fun y => F (x, y)) w) z

theorem affine_bound (a : ℂ) {f : ℂ → ℂ} {z : ℂ} {r D : ℝ} (hr : 0 < r)
    (hh : ∀ x ∈ closedBall z r, AnalyticAt ℂ f x)
    (hb : ∀ x ∈ closedBall z r, ‖f x‖ ≤ D) :
    ‖affine a f z‖ ≤ D * (1 + ‖a‖ / r) := by
  have hcl : closure (ball z r) ⊆ closedBall z r :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hd : DiffContOnCl ℂ f (ball z r) :=
    ⟨fun x hx => (hh x (ball_subset_closedBall hx)).differentiableAt.differentiableWithinAt,
      fun x hx => (hh x (hcl hx)).continuousAt.continuousWithinAt⟩
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd
    (fun x hx => hb x (mem_closedBall.mpr (mem_sphere.mp hx).le))
  calc
    ‖affine a f z‖ ≤ ‖f z‖ + ‖a * deriv f z‖ := norm_add_le _ _
    _ = ‖f z‖ + ‖a‖ * ‖deriv f z‖ := by rw [norm_mul]
    _ ≤ D + ‖a‖ * (D / r) := add_le_add (hb z (mem_closedBall_self hr.le))
      (mul_le_mul_of_nonneg_left hder (norm_nonneg _))
    _ = _ := by ring

private theorem partial_value {F : ℂ × ℂ → ℂ} {x w : ℂ}
    (h : AnalyticAt ℂ F (x, w)) :
    deriv (fun y => F (x, y)) w = fderiv ℂ F (x, w) (0, 1) := by
  have hp : HasDerivAt (fun y : ℂ => (x, y)) ((0, 1) : ℂ × ℂ) w := by
    first
    | exact (hasDerivAt_const w x).prodMk (hasDerivAt_id w)
    | exact (hasDerivAt_const w x).prod (hasDerivAt_id w)
    | fun_prop
  exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt w hp).deriv

theorem analytic_partial {F : ℂ × ℂ → ℂ} {z w : ℂ} (h : AnalyticAt ℂ F (z, w)) :
    AnalyticAt ℂ (fun x => deriv (fun y => F (x, y)) w) z := by
  have hi : AnalyticAt ℂ (fun x : ℂ => (x, w)) z := by fun_prop
  have hd : AnalyticAt ℂ (fun x : ℂ => fderiv ℂ F (x, w)) z := by
    first | exact h.fderiv.comp hi | exact h.fderiv.comp z hi | fun_prop
  have hv : AnalyticAt ℂ (fun x : ℂ => fderiv ℂ F (x, w) ((0, 1) : ℂ × ℂ)) z := by
    first | exact hd.clm_apply analyticAt_const | fun_prop
  apply hv.congr
  have he : ∀ᶠ x in 𝓝 z, AnalyticAt ℂ F (x, w) :=
    hi.continuousAt.tendsto.eventually h.eventually_analyticAt
  filter_upwards [he] with x hx
  exact (partial_value hx).symm

theorem mixed_bound (a : ℂ) {F : ℂ × ℂ → ℂ} {z w : ℂ} {r D : ℝ} (hr : 0 < r)
    (hh : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall w r, AnalyticAt ℂ F (x, y))
    (hb : ∀ x ∈ closedBall z r, ∀ y ∈ closedBall w r, ‖F (x, y)‖ ≤ D) :
    ‖mixed a F z w‖ ≤ D * (1 + ‖a‖ / r)^2 := by
  let G := fun x => affine a (fun y => F (x, y)) w
  have hg (x : ℂ) (hx : x ∈ closedBall z r) : AnalyticAt ℂ G x := by
    have h := hh x hx w (mem_closedBall_self hr.le)
    have hi : AnalyticAt ℂ (fun t : ℂ => (t, w)) x := by fun_prop
    have hv : AnalyticAt ℂ (fun t => F (t, w)) x := by
      first | exact h.comp hi | exact h.comp x hi
    have hc : AnalyticAt ℂ (fun _ : ℂ => a) x := analyticAt_const
    exact hv.add (hc.mul (analytic_partial h))
  have hG (x : ℂ) (hx : x ∈ closedBall z r) :
      ‖G x‖ ≤ D * (1 + ‖a‖ / r) := by
    apply affine_bound a hr _ (hb x hx)
    intro y hy
    have hi : AnalyticAt ℂ (fun t : ℂ => (x, t)) y := by fun_prop
    first | exact (hh x hx y hy).comp hi | exact (hh x hx y hy).comp y hi
  calc
    ‖mixed a F z w‖ ≤ (D * (1 + ‖a‖ / r)) * (1 + ‖a‖ / r) := affine_bound a hr hg hG
    _ = _ := by ring

theorem mixed_tendsto_zero {ι : Type*} {l : Filter ι} (a z w : ℂ) {r : ℝ}
    (hr : 0 < r) (E : ι → ℂ × ℂ → ℂ) (δ : ι → ℝ)
    (hδ : Tendsto δ l (𝓝 0))
    (hh : ∀ᶠ i in l, ∀ x ∈ closedBall z r, ∀ y ∈ closedBall w r,
      AnalyticAt ℂ (E i) (x, y))
    (hb : ∀ᶠ i in l, ∀ x ∈ closedBall z r, ∀ y ∈ closedBall w r,
      ‖E i (x, y)‖ ≤ δ i) :
    Tendsto (fun i => mixed a (E i) z w) l (𝓝 0) := by
  have hd : Tendsto (fun i => δ i * (1 + ‖a‖ / r)^2) l (𝓝 0) := by
    simpa only [zero_mul] using hδ.mul_const ((1 + ‖a‖ / r)^2)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hh, hb, (tendsto_order.mp hd).2 ε hε] with i hi bi hεi
  simpa only [dist_zero_right] using (mixed_bound a hr hi bi).trans_lt hεi

end
end ShiftCauchy

#find AnalyticAt _ (fderiv _ _) _
#find AnalyticAt ℂ (fun x : ℂ => (_ x : (ℂ × ℂ) →L[ℂ] ℂ) (_ x)) _
#find HasFDerivAt _ _ _ → HasDerivAt _ _ _ → HasDerivAt _ _ _
```
