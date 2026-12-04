```lean
namespace SwirlDatum

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem compact_admissible {u : X → X} (cu : ContDiff ℝ ∞ u)
    (hu : HasCompactSupport u) (du : ∀ x, divR u x = 0) : AdmissibleInit u := by
  refine ⟨cu, du, ?_⟩
  intro m K
  let d := iteratedFDeriv ℝ m u
  have cd : Continuous d := ContDiff.continuous_iteratedFDeriv
    (show (m : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top) cu
  have hd : HasCompactSupport d := hu.iteratedFDeriv m
  have cp : Continuous (fun x : X => (1 + ‖x‖) ^ K) :=
    (continuous_const.add continuous_norm).rpow_const (fun x => Or.inl (by positivity))
  have hs : HasCompactSupport (fun x : X => ‖d x‖ * (1 + ‖x‖) ^ K) :=
    hd.norm.mul_right
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous (cd.norm.mul cp)
  refine ⟨C, fun x => (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity : 0 < 1 + ‖x‖) K)).2 ?_⟩
  have hn : 0 ≤ ‖d x‖ * (1 + ‖x‖) ^ K := by positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hC x

noncomputable def e (i : Fin 3) : X := EuclideanSpace.single i 1

noncomputable def vec (A B C : X → ℝ) (x : X) : X :=
  A x • e 0 + B x • e 1 + C x • e 2

theorem div_vec {A B C : X → ℝ} {a b c : X →L[ℝ] ℝ} {x : X}
    (da : HasFDerivAt A a x) (db : HasFDerivAt B b x) (dc : HasFDerivAt C c x) :
    divR (vec A B C) x = a (e 0) + b (e 1) + c (e 2) := by
  have h : HasFDerivAt (vec A B C)
      (a.smulRight (e 0) + b.smulRight (e 1) + c.smulRight (e 2)) x :=
    ((da.smul_const _).add (db.smul_const _)).add (dc.smul_const _)
  unfold divR
  rw [h.fderiv]
  change (LinearMap.trace ℝ X)
    ((a.toLinearMap.smulRight (e 0) + b.toLinearMap.smulRight (e 1)) +
      c.toLinearMap.smulRight (e 2)) = _
  rw [map_add, map_add, LinearMap.trace_smulRight, LinearMap.trace_smulRight,
    LinearMap.trace_smulRight]
  rfl

noncomputable def coord (i : Fin 3) : X →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp] theorem coord_e (i j : Fin 3) : coord i (e j) = if j = i then 1 else 0 := by
  change EuclideanSpace.single j (1 : ℝ) i = _
  simp [EuclideanSpace.single, Pi.single_apply]

#check hasFDerivAt_norm_sq
#check hasFDerivAt_norm_sq_apply
#check EuclideanSpace.norm_sq_eq
#check PiLp.norm_sq_eq_of_L2
#check ContDiff.contDiff_deriv
#check ContDiff.contDiffAt
#check ContDiffBump.eq_one
#check ContDiffBump.eventuallyEq_one
#check ContDiffBump.eq_zero
#check ContDiffBump.zero_of_le_dist
#check HasDerivAt.comp_hasFDerivAt
#check HasFDerivAt.fun_mul
#check Filter.EventuallyEq.deriv_eq
#check HasCompactSupport.eq_zero_of_notMem
#check EuclideanSpace.inner_single_right
#check PiLp.inner_single_right

end SwirlDatum
```
