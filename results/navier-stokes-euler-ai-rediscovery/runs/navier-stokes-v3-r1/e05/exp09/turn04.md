```lean
open scoped InnerProductSpace BigOperators

namespace GaussianFlux

abbrev X := EuclideanSpace ℝ (Fin 3)
noncomputable def axis (i : Fin 3) : X := EuclideanSpace.single i 1
noncomputable def weight (ν : ℝ) (y : X) := Real.exp (-‖y‖^2 / (4 * ν))
noncomputable def dens (v : X) := ‖v‖^2 / 2

noncomputable def current (ν : ℝ) (i : Fin 3) (y v u : X) (q : ℝ) :=
  weight ν y * (ν * ⟪v,u⟫_ℝ - (q + dens v) * v i)

noncomputable def currentSlope (ν : ℝ) (i : Fin 3) (y v u w : X) (q qi : ℝ) :=
  weight ν y * (ν * ‖u‖^2 +
    (ν * ⟪v,w⟫_ℝ - (v i + y i / 2) * ⟪v,u⟫_ℝ - qi * v i) -
    (q + dens v) * u i + ((q + dens v) / (2 * ν)) * (y i * v i))

theorem current_hasDerivAt {ν : ℝ} (hν : ν ≠ 0) (i : Fin 3)
    {z V U : ℝ → X} {Q : ℝ → ℝ} {a qi : ℝ} {w : X}
    (hz : HasDerivAt z (axis i) a) (hv : HasDerivAt V (U a) a)
    (hu : HasDerivAt U w a) (hq : HasDerivAt Q qi a) :
    HasDerivAt (fun r => current ν i (z r) (V r) (U r) (Q r))
      (currentSlope ν i (z a) (V a) (U a) w (Q a) qi) a := by
  have he : HasDerivAt (fun r => dens (V r)) ⟪V a,U a⟫_ℝ a := by
    convert (hv.norm_sq.div_const 2) using 1 <;> first | rfl | ring
  have hw : HasDerivAt (fun r => weight ν (z r))
      (weight ν (z a) * (-(z a i / (2*ν)))) a := by
    convert ((hz.norm_sq.neg.div_const (4*ν)).exp) using 1 <;> first
      | rfl
      | (simp [axis, weight, EuclideanSpace.inner_single_right] <;>
          field_simp [hν] <;> ring)
  have hc : HasDerivAt (fun r => V r i) (U a i) a :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt a hv
  have h := hw.fun_mul (((HasDerivAt.inner ℝ hv hu).const_mul ν).sub
    ((hq.add he).fun_mul hc))
  convert h using 1 <;> first
    | rfl
    | (simp only [currentSlope, real_inner_self_eq_norm_sq] <;>
        field_simp [hν] <;> ring)

theorem local_balance (ν q : ℝ) (y v vt : X) (u w : Fin 3 → X) (qi : Fin 3 → ℝ)
    (hpde : vt + (1 / 2 : ℝ) • v = ∑ i, (ν • w i -
      (v i + y i / 2) • u i - qi i • axis i))
    (hdiv : ∑ i, u i i = 0) :
    (∑ i, currentSlope ν i y v (u i) (w i) q (qi i)) =
      weight ν y * (⟪v,vt⟫_ℝ + dens v + ν * ∑ i, ‖u i‖^2) +
      weight ν y * ((q + dens v) / (2 * ν)) * ∑ i, y i * v i := by
  have hvel : ⟪v,vt⟫_ℝ + dens v = ∑ i,
      (ν * ⟪v,w i⟫_ℝ - (v i + y i / 2) * ⟪v,u i⟫_ℝ - qi i * v i) := by
    have h := congrArg (fun z : X => ⟪v,z⟫_ℝ) hpde
    simpa [axis, dens, inner_add_right, inner_sub_right, inner_sum, inner_smul_right,
      EuclideanSpace.inner_single_right, real_inner_self_eq_norm_sq, div_eq_mul_inv,
      mul_comm] using h
  unfold currentSlope
  rw [← Finset.mul_sum, hvel]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdiv]
  ring

end GaussianFlux
```
