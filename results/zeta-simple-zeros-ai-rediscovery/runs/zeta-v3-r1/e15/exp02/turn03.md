```lean
namespace PairPoleExtension

open MeasureTheory Filter Metric Set
open scoped Topology

noncomputable section

def J (ℓ : ℝ) (z : ℂ) : ℂ :=
  ∫ r : ℝ in 0..ℓ, Complex.exp (-z * (r : ℂ))

private theorem J_deriv (ℓ : ℝ) (z : ℂ) :
    HasDerivAt (J ℓ)
      (∫ r : ℝ in 0..ℓ, Complex.exp (-z * (r : ℂ)) * (-1 * (r : ℂ))) z := by
  let F := fun (x : ℂ) (r : ℝ) => Complex.exp (-x * (r : ℂ))
  let G := fun (x : ℂ) (r : ℝ) => F x r * (-1 * (r : ℂ))
  have hF (x : ℂ) : Continuous (F x) := by dsimp [F]; fun_prop
  have hG : Continuous (fun p : ℂ × ℝ => G p.1 p.2) := by dsimp [G, F]; fun_prop
  have hd (x : ℂ) (r : ℝ) : HasDerivAt (fun y => F y r) (G x r) x := by
    have h : HasDerivAt (fun y : ℂ => -y * (r : ℂ)) (-1 * (r : ℂ)) x :=
      (hasDerivAt_id x).neg.mul_const (r : ℂ)
    exact (Complex.hasDerivAt_exp _).comp x h
  have hK : IsCompact (closedBall z 1 ×ˢ uIcc (0 : ℝ) ℓ) :=
    (isCompact_closedBall z 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  have hs : ball z 1 ∈ 𝓝 z := ball_mem_nhds _ (by norm_num)
  have hc : Continuous (G z) :=
    hG.comp (show Continuous (fun r : ℝ => (z, r)) by fun_prop)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => C) hs
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable)
    ((hF z).intervalIntegrable _ _) hc.aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · exact Eventually.of_forall fun r hr x hx =>
      hC (x, r) ⟨ball_subset_closedBall hx, hr.1.le, hr.2⟩
  · exact Eventually.of_forall fun r _ x _ => hd x r

theorem J_analytic (ℓ : ℝ) (z : ℂ) : AnalyticAt ℂ (J ℓ) z :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (Eventually.of_forall fun w => (J_deriv ℓ w).differentiableAt)

def extension (A B ℓ : ℝ) (p : ℂ × ℂ) : ℂ :=
  Complex.exp (-p.1 * (A : ℂ) - p.2 * (B : ℂ)) * J ℓ (p.1 + p.2)

theorem jointly_analytic (A B ℓ : ℝ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (extension A B ℓ) p := by
  have he : AnalyticAt ℂ (fun q : ℂ × ℂ =>
      Complex.exp (-q.1 * (A : ℂ) - q.2 * (B : ℂ))) p := by
    first | fun_prop | exact (Complex.analyticAt_exp _).comp (by fun_prop)
  have ha : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1 + q.2) p := by fun_prop
  exact he.mul ((J_analytic ℓ (p.1 + p.2)).comp ha)

theorem extension_eq_integral (A B ℓ : ℝ) (α β : ℂ) :
    extension A B ℓ (α, β) = ∫ r : ℝ in 0..ℓ,
      Complex.exp (-α * ((A : ℂ) + r) - β * ((B : ℂ) + r)) := by
  unfold extension J
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  rw [← Complex.exp_add]
  congr 1
  change -α * (A : ℂ) - β * (B : ℂ) + -(α + β) * (r : ℂ) = _
  ring

theorem on_hyperplane (A B ℓ : ℝ) (α : ℂ) :
    extension A B ℓ (α, -α) = (ℓ : ℂ) * Complex.exp (-α * A + α * B) := by
  have hJ : J ℓ 0 = (ℓ : ℂ) := by
    simp [J, intervalIntegral.integral_const, Algebra.smul_def]
  change Complex.exp (-α * (A : ℂ) - -α * (B : ℂ)) * J ℓ (α + -α) = _
  rw [add_neg_cancel, hJ, show -α * (A : ℂ) - -α * (B : ℂ) =
    -α * (A : ℂ) + α * (B : ℂ) by ring, mul_comm]

end
end PairPoleExtension

#check (show _ from by first | exact @Convex.norm_image_sub_le_of_norm_fderiv_le | exact ())
#check (show _ from by first | exact @Convex.norm_image_sub_le_of_norm_fderivWithin_le | exact ())
#check (show _ from by first | exact @Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le | exact ())
#check (show _ from by first | exact @HasDerivAt.hasFDerivAt | exact ())
#check (show _ from by first | exact @Complex.norm_deriv_le_of_forall_mem_sphere_norm_le | exact ())
#check (show _ from by first | exact @AnalyticAt.dslope | exact ())
#check (show _ from by first | exact @Complex.ofReal_log | exact ())
```
