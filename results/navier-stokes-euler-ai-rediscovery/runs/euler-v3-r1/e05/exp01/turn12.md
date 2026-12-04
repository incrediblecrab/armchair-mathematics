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
  have hp (x : X) : 0 < 1 + ‖x‖ := by positivity
  have cp₀ : Continuous (fun x : X => 1 + ‖x‖) := continuous_const.add continuous_norm
  have cp : Continuous (fun x : X => (1 + ‖x‖) ^ K) :=
    cp₀.rpow_const (fun x => Or.inl (hp x).ne')
  have hs : HasCompactSupport (fun x : X => ‖d x‖ * (1 + ‖x‖) ^ K) :=
    hd.norm.mul_right
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous (cd.norm.mul cp)
  refine ⟨C, fun x => (le_div_iff₀ (Real.rpow_pos_of_pos (hp x) K)).2 ?_⟩
  have hn := mul_nonneg (norm_nonneg (d x)) (Real.rpow_pos_of_pos (hp x) K).le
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

@[simp] theorem coord_e (i j : Fin 3) : coord i (e j) = if i = j then 1 else 0 := by
  change EuclideanSpace.single j (1 : ℝ) i = _
  simp [EuclideanSpace.single]

noncomputable def s (x : X) := coord 0 x * coord 0 x + coord 1 x * coord 1 x

noncomputable def ds (x : X) : X →L[ℝ] ℝ :=
  (coord 0 x • coord 0 + coord 0 x • coord 0) +
  (coord 1 x • coord 1 + coord 1 x • coord 1)

theorem has_s (x : X) : HasFDerivAt s (ds x) x :=
  (((coord 0).hasFDerivAt).fun_mul (coord 0).hasFDerivAt).add
    (((coord 1).hasFDerivAt).fun_mul (coord 1).hasFDerivAt)

noncomputable def cyl (A B C : X → ℝ) : X → X :=
  vec (fun x => coord 0 x * A x - coord 1 x * B x)
      (fun x => coord 1 x * A x + coord 0 x * B x) C

theorem cyl_div {A B C : X → ℝ} {x : X} {As Az Bs Bz Cs Cz : ℝ}
    (hA : HasFDerivAt A (As • ds x + Az • coord 2) x)
    (hB : HasFDerivAt B (Bs • ds x + Bz • coord 2) x)
    (hC : HasFDerivAt C (Cs • ds x + Cz • coord 2) x) :
    divR (cyl A B C) x = 2 * A x + 2 * s x * As + Cz := by
  have h := div_vec (A := fun y => coord 0 y * A y - coord 1 y * B y)
    (B := fun y => coord 1 y * A y + coord 0 y * B y)
    (((coord 0).hasFDerivAt.fun_mul hA).sub ((coord 1).hasFDerivAt.fun_mul hB))
    (((coord 1).hasFDerivAt.fun_mul hA).add ((coord 0).hasFDerivAt.fun_mul hB)) hC
  unfold cyl
  rw [h]
  simp [ds, s, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul] <;> ring

theorem cyl_smooth {A B C : X → ℝ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) : ContDiff ℝ ∞ (cyl A B C) := by
  unfold cyl vec
  fun_prop

#check contDiff_infty_iff_deriv
#check contDiff_infty_iff_fderiv
#check ContDiff.fderiv_right
#check ContDiff.iteratedDeriv
#check HasCompactSupport.smul_right
#check Metric.isCompact_closedBall
#check Fin.sum_univ_three
#check Real.sq_abs
#check HasCompactSupport.exists_compact_iff
#check HasCompactSupport.exists_pos_le_norm

end SwirlDatum
```
