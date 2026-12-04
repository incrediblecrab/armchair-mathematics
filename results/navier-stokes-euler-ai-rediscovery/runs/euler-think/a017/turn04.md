```lean
open CircleCascade in
/-- A bound on a signed time primitive of the pressure Hessian suffices; no
pointwise bound on the Hessian or on the turning rate of `q` is needed.
If `β < 1` and the initial energy below is uniform over vorticity paths,
the resulting bound on `‖q b‖` is integrable up to `T`. -/
theorem jacobi_growth_of_symmetric_pressure_primitive
    {q w : ℝ → X} {B H : ℝ → X →L[ℝ] X} {l b T β : ℝ}
    (hlb : l ≤ b) (hb : b < T) (hβ : 0 < β)
    (hq : ∀ s ∈ Icc l b, HasDerivAt q (w s) s)
    (hw : ∀ s ∈ Icc l b, HasDerivAt w (-(H s (q s))) s)
    (hB : ∀ s ∈ Icc l b, HasDerivAt B (H s) s)
    (hsym : ∀ s ∈ Icc l b, ∀ u v : X,
      Inner.inner ℝ (B s u) v = Inner.inner ℝ u (B s v))
    (hsmall : ∀ s ∈ Icc l b, (T - s) * ‖B s‖ ≤ β) :
    let z := fun s => (T - s) • (w s + B s (q s))
    let E := fun s => ‖β • q s‖ ^ 2 + ‖z s‖ ^ 2
    Real.exp (2 * β * Real.log (T - b)) * E b ≤
      Real.exp (2 * β * Real.log (T - l)) * E l := by
  let r (s : ℝ) := T - s
  let x (s : ℝ) := β • q s
  let u (s : ℝ) := w s + B s (q s)
  let z (s : ℝ) := r s • u s
  let E (s : ℝ) := ‖x s‖ ^ 2 + ‖z s‖ ^ 2
  let V (s : ℝ) := Real.exp (2 * β * Real.log (r s)) * E s
  change V b ≤ V l
  have contraction (P : X →L[ℝ] X) (hn : ∀ a, ‖P a‖ ≤ ‖a‖)
      (hs : ∀ a b, Inner.inner ℝ (P a) b = Inner.inner ℝ a (P b)) (a b : X) :
      Inner.inner ℝ (a + P b) (b - P a) ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    have young (m n : X) : 2 * Inner.inner ℝ m n ≤ ‖m‖ ^ 2 + ‖n‖ ^ 2 := by
      nlinarith only [real_inner_le_norm m n, sq_nonneg (‖m‖ - ‖n‖)]
    have addid (m n : X) :
        ‖m + n‖ ^ 2 = ‖m‖ ^ 2 + 2 * Inner.inner ℝ m n + ‖n‖ ^ 2 := by
      calc
        _ = Inner.inner ℝ (m + n) (m + n) := (real_inner_self_eq_norm_sq _).symm
        _ = _ := by
          simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
            real_inner_comm n m] <;> ring
    have subid (m n : X) :
        ‖m - n‖ ^ 2 = ‖m‖ ^ 2 - 2 * Inner.inner ℝ m n + ‖n‖ ^ 2 := by
      rw [sub_eq_add_neg, addid, inner_neg_right, norm_neg]
      ring
    have he := young (a + P b) (b - P a)
    have hc : Inner.inner ℝ a (P b) = Inner.inner ℝ b (P a) :=
      (real_inner_comm _ _).trans (hs b a)
    rw [addid, subid, hc] at he
    linarith only [he, pow_le_pow_left₀ (norm_nonneg _) (hn a) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hn b) 2]
  have key (s : ℝ) (hs : s ∈ Icc l b) :
      DifferentiableAt ℝ V s ∧ deriv V s ≤ 0 := by
    have hr : 0 < r s := sub_pos.mpr (hs.2.trans_lt hb)
    have dr : HasDerivAt r (-1) s := by
      convert (hasDerivAt_const s T).sub (hasDerivAt_id s) using 1 <;>
        first | rfl | norm_num [r, Pi.sub_def, id]
    have dbq : HasDerivAt (fun t => B t (q t)) (H s (q s) + B s (w s)) s := by
      simpa only [add_comm] using (hB s hs).clm_apply (hq s hs)
    have du : HasDerivAt u (B s (w s)) s := by
      convert (hw s hs).add dbq using 1 <;> first | rfl | abel
    have dx : HasDerivAt x (β • w s) s := by
      first
      | exact (hq s hs).const_smul β
      | simpa [x] using (hasDerivAt_const s β).smul (hq s hs)
    let dz := -(u s) + r s • B s (w s)
    have hz : HasDerivAt z dz s := by
      convert dr.smul du using 1 <;> first | rfl | simp [dz, add_comm]
    let P : X →L[ℝ] X := (r s / β) • B s
    have ps (a b : X) : Inner.inner ℝ (P a) b = Inner.inner ℝ a (P b) := by
      simp only [P, ContinuousLinearMap.smul_apply, real_inner_smul_left,
        real_inner_smul_right, hsym s hs a b]
    have pn (a : X) : ‖P a‖ ≤ ‖a‖ := by
      simp only [P, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hr.le hβ.le)]
      calc
        _ ≤ (r s / β) * (‖B s‖ * ‖a‖) :=
          mul_le_mul_of_nonneg_left ((B s).le_opNorm _) (div_nonneg hr.le hβ.le)
        _ = (r s * ‖B s‖ / β) * ‖a‖ := by ring
        _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right
          ((div_le_iff₀ hβ).mpr (by simpa [r] using hsmall s hs)) (norm_nonneg _)
        _ = _ := one_mul _
    have py : z s - P (x s) = r s • w s := by
      simp [z, u, P, x, smul_add, smul_smul, hβ.ne']
    have coef : β * (r s / β * r s) = r s * r s := by
      field_simp [hβ.ne']
    have rz : r s • dz = -(z s) + β • P (r s • w s) := by
      simp only [dz, z, P, ContinuousLinearMap.smul_apply, map_smul, smul_add,
        smul_neg, smul_smul, coef]
    let J := Inner.inner ℝ (x s) (β • w s) + Inner.inner ℝ (z s) dz
    have identity : r s * J =
        β * Inner.inner ℝ (x s + P (z s)) (z s - P (x s)) - ‖z s‖ ^ 2 := by
      have hh := congrArg (fun y : X => Inner.inner ℝ (z s) y) rz
      change Inner.inner ℝ (z s) (r s • dz) =
        Inner.inner ℝ (z s) (-(z s) + β • P (r s • w s)) at hh
      rw [real_inner_smul_right, inner_add_right, inner_neg_right,
        real_inner_self_eq_norm_sq, real_inner_smul_right,
        ← ps (z s) (r s • w s)] at hh
      dsimp only [J]
      rw [mul_add, hh, py, inner_add_left]
      simp only [real_inner_smul_right]
      ring
    have hJ : r s * J ≤ β * E s := by
      rw [identity]
      exact (sub_le_self _ (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (contraction P pn ps (x s) (z s)) hβ.le)
    have dE : HasDerivAt E (2 * J) s := by
      convert dx.norm_sq.add hz.norm_sq using 1 <;>
        first | rfl | (simp only [J, real_inner_comm (β • w s) (x s),
          real_inner_comm dz (z s)] <;> ring)
    have dV : HasDerivAt V
        (Real.exp (2 * β * Real.log (r s)) * ((2 / r s) * (r s * J - β * E s))) s := by
      convert (((dr.log hr.ne').const_mul (2 * β)).exp.mul dE) using 1 <;>
        first | rfl | (field_simp [hr.ne'] <;> ring)
    refine ⟨dV.differentiableAt, dV.deriv ▸ ?_⟩
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) hr.le) (sub_nonpos.mpr hJ))
  rcases hlb.eq_or_lt with he | hlt
  · rw [he]
  have cv : ContinuousOn V (Icc l b) :=
    fun s hs => (key s hs).1.continuousAt.continuousWithinAt
  obtain ⟨s, hs, he⟩ := exists_deriv_eq_slope V hlt cv
    (fun s hs => (key s ⟨hs.1.le, hs.2.le⟩).1.differentiableWithinAt)
  have hn := (key s ⟨hs.1.le, hs.2.le⟩).2
  rw [he] at hn
  exact sub_nonpos.mp (by simpa only [zero_mul] using
    (div_le_iff₀ (sub_pos.mpr hlt)).mp hn)
```
