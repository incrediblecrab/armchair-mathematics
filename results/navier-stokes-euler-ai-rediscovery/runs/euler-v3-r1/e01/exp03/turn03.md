```lean
namespace PressureGlue

open ContDiff Set MeasureTheory Filter
open scoped Topology

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem normalized_smooth {s : Set ℝ} (p : X → ℝ → ℝ)
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ s)) :
    ContDiffOn ℝ ∞ (↿(fun (x : X) (t : ℝ) => p x t - p 0 t)) (univ ×ˢ s) := by
  have hc : ContDiff ℝ ∞ (fun w : X × ℝ => ((0 : X), w.2)) :=
    contDiff_const.prodMk contDiff_snd
  exact hp.sub (hp.comp hc.contDiffOn (fun w hw => ⟨mem_univ _, hw.2⟩))

theorem spatial_diff {s : Set ℝ} {t : ℝ} (ht : t ∈ s) (p : X → ℝ → ℝ)
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ s)) : Differentiable ℝ (p · t) := by
  have hc : ContDiff ℝ ∞ (fun x : X => (x, t)) := contDiff_id.prodMk contDiff_const
  have h : ContDiffOn ℝ ∞ (p · t) univ :=
    hp.comp hc.contDiffOn (fun x _ => ⟨mem_univ _, ht⟩)
  exact (contDiffOn_univ.mp h).differentiable (by simp)

theorem normalized_gradient (p : X → ℝ) (c : ℝ) (x : X) (hp : Differentiable ℝ p) :
    gradient (fun y => p y - c) x = gradient p x := by
  simp [gradient, fderiv_sub (hp x) (differentiableAt_const c)]

theorem fderiv_eq_of_gradient_eq {p q : X → ℝ} {x : X}
    (h : gradient p x = gradient q x) : fderiv ℝ p x = fderiv ℝ q x := by
  simpa [gradient] using congrArg (InnerProductSpace.toDual ℝ X) h

#check Convex.is_const_of_fderivWithin_eq_zero
#check Convex.eqOn_of_fderivWithin_eq
#check eq_of_fderiv_eq
#check EulerPatch.global_iff_compatible

end PressureGlue
```
