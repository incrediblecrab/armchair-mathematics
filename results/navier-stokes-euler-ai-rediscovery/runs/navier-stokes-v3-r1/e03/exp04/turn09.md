```lean
open Filter Topology
open scoped Laplacian
namespace ZoomJet

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Jet := X × (X →L[ℝ] X) × (X →L[ℝ] (X →L[ℝ] X)) × (X →L[ℝ] X)

noncomputable def jet (U : X → X) (y : X) : Jet :=
  (U y, fderiv ℝ U y, fderiv ℝ (fderiv ℝ U) y, fderiv ℝ (Δ U) y)

noncomputable def residual (ν : ℝ) (U : X → X) (y : X) : X :=
  (1 / 2 : ℝ) • (U y + fderiv ℝ U y y) + fderiv ℝ U y (U y) - ν • (Δ U y)

noncomputable def jetEval (ν : ℝ) (y a : X) (J : Jet) : X :=
  (1 / 2 : ℝ) • (J.2.1 a + (J.2.1 a + J.2.2.1 a y)) +
    (J.2.1 (J.2.1 a) + J.2.2.1 a J.1) - ν • J.2.2.2 a

def RegularAt (U : X → X) (y : X) : Prop :=
  DifferentiableAt ℝ U y ∧ DifferentiableAt ℝ (fderiv ℝ U) y ∧
    DifferentiableAt ℝ (Δ U) y

theorem residual_fderiv (ν : ℝ) {U : X → X} {y : X} (a : X) (hU : RegularAt U y) :
    fderiv ℝ (residual ν U) y a = jetEval ν y a (jet U y) := by
  have hu := hU.1.hasFDerivAt
  have hdu := hU.2.1.hasFDerivAt
  have hy := hdu.clm_apply (hasFDerivAt_id (𝕜 := ℝ) y)
  have hn := hdu.clm_apply hu
  have h := (((hu.add hy).const_smul (1 / 2 : ℝ)).add hn).sub
    (hU.2.2.hasFDerivAt.const_smul ν)
  change HasFDerivAt (residual ν U) _ y at h
  rw [h.fderiv]
  first
  | rfl
  | simp [jetEval, jet, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

noncomputable def probe (ν : ℝ) (U : X → X) (y a b : X) : ℝ :=
  inner ℝ b (fderiv ℝ (residual ν U) y a) -
    inner ℝ a (fderiv ℝ (residual ν U) y b)

noncomputable def probeJet (ν : ℝ) (y a b : X) (J : Jet) : ℝ :=
  inner ℝ b (jetEval ν y a J) - inner ℝ a (jetEval ν y b J)

theorem probe_eq (ν : ℝ) {U : X → X} {y : X} (a b : X) (hU : RegularAt U y) :
    probe ν U y a b = probeJet ν y a b (jet U y) := by
  unfold probe probeJet
  rw [residual_fderiv ν a hU, residual_fderiv ν b hU]

set_option maxHeartbeats 2000000 in
theorem probeJet_continuous (ν : ℝ) (y a b : X) : Continuous (probeJet ν y a b) := by
  unfold probeJet jetEval
  fun_prop

theorem probe_limit {I : Type*} {l : Filter I} {V : I → X → X} {U : X → X}
    (ν : ℝ) (y a b : X) (hU : RegularAt U y) (hV : ∀ᶠ i in l, RegularAt (V i) y)
    (hj : Tendsto (fun i => jet (V i) y) l (𝓝 (jet U y))) :
    Tendsto (fun i => probe ν (V i) y a b) l (𝓝 (probe ν U y a b)) := by
  rw [probe_eq ν a b hU]
  apply ((probeJet_continuous ν y a b).continuousAt.tendsto.comp hj).congr'
  filter_upwards [hV] with i hi
  exact (probe_eq ν a b hi).symm

theorem stationary_subsequence_screen {I : Type*} {l : Filter I} [l.NeBot]
    {V : I → X → X} {U : X → X} {d : I → ℝ} (ν : ℝ) (y a b : X)
    (hU : RegularAt U y) (hV : ∀ᶠ i in l, RegularAt (V i) y)
    (hj : Tendsto (fun i => jet (V i) y) l (𝓝 (jet U y)))
    (hbal : Tendsto (fun i => d i + probe ν (V i) y a b) l (𝓝 0))
    (hd : Tendsto d l (𝓝 0)) :
    probe ν U y a b = 0 := by
  have hp := probe_limit ν y a b hU hV hj
  have h := tendsto_nhds_unique (hd.add hp) hbal
  simpa only [zero_add] using h

end ZoomJet
```
