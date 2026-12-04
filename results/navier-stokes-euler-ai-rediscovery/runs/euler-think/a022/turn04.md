```lean
-- For two particles on a local smooth branch, the logarithmic stretching rate
-- satisfies a Riccati equation. Its curvature uses only the longitudinal
-- pressure-gradient increment and the accumulated transverse pressure torque.
-- Subtracting any scalar multiple of the separation leaves that torque unchanged.
theorem local_euler_pair_pressure_curvature
    {v : VortexTube.X → ℝ → VortexTube.X} {p : VortexTube.X → ℝ → ℝ}
    {x z : ℝ → VortexTube.X} {a b : ℝ} (κ : ℝ → ℝ)
    (hv : ∀ y t, t ∈ uIcc a b → DifferentiableAt ℝ (↿v) (y, t))
    (heq : ∀ y t, t ∈ uIcc a b →
      deriv (v y ·) t + fderiv ℝ (v · t) y (v y t) = -gradient (p · t) y)
    (hx : ∀ t ∈ uIcc a b, HasDerivAt x (v (x t) t) t)
    (hz : ∀ t ∈ uIcc a b, HasDerivAt z (v (z t) t) t)
    (cp : ContinuousOn
      (fun s => gradient (p · s) (x s) - gradient (p · s) (z s)) (uIcc a b))
    (hn : 0 < ‖x b - z b‖) :
    let Y := fun s => x s - z s
    let U := fun s => v (x s) s - v (z s) s
    let A := fun s => gradient (p · s) (x s) - gradient (p · s) (z s)
    let e := Y b
    let B := fun s => A s - κ s • Y s
    let L := (Inner.inner ℝ e (Y a) • U a - Inner.inner ℝ e (U a) • Y a) +
      (∫ s in a..b, Inner.inner ℝ e (B s) • Y s - Inner.inner ℝ e (Y s) • B s)
    let α := fun s => Inner.inner ℝ (Y s) (U s) / ‖Y s‖ ^ 2
    HasDerivAt α
      (‖L‖ ^ 2 / ‖e‖ ^ 6 - Inner.inner ℝ e (A b) / ‖e‖ ^ 2 - α b ^ 2) b := by
  let Y := fun s => x s - z s
  let U := fun s => v (x s) s - v (z s) s
  let A := fun s => gradient (p · s) (x s) - gradient (p · s) (z s)
  let e := Y b
  let B := fun s => A s - κ s • Y s
  let Z := fun s => Inner.inner ℝ e (Y s) • U s - Inner.inner ℝ e (U s) • Y s
  let τ := fun s => Inner.inner ℝ e (A s) • Y s - Inner.inner ℝ e (Y s) • A s
  let L := Z a +
    (∫ s in a..b, Inner.inner ℝ e (B s) • Y s - Inner.inner ℝ e (Y s) • B s)
  let α := fun s => Inner.inner ℝ (Y s) (U s) / ‖Y s‖ ^ 2
  change HasDerivAt α
    (‖L‖ ^ 2 / ‖e‖ ^ 6 - Inner.inner ℝ e (A b) / ‖e‖ ^ 2 - α b ^ 2) b
  let V : VortexTube.X × ℝ → VortexTube.X := fun y => v y.1 y.2
  have accel (q : ℝ → VortexTube.X) (t : ℝ) (ht : t ∈ uIcc a b)
      (hq : HasDerivAt q (v (q t) t) t) :
      HasDerivAt (fun s => v (q s) s) (-gradient (p · t) (q t)) t := by
    have hd : DifferentiableAt ℝ V (q t, t) := hv (q t) t ht
    let D := fderiv ℝ V (q t, t)
    have chain (k : ℝ → VortexTube.X × ℝ) (w : VortexTube.X × ℝ)
        (hk : k t = (q t, t)) (hw : HasDerivAt k w t) :
        HasDerivAt (V ∘ k) (D w) t := by
      have hdk : HasFDerivAt V D (k t) := by rw [hk]; exact hd.hasFDerivAt
      exact hdk.comp_hasDerivAt t hw
    have hpath : HasDerivAt (fun s => v (q s) s) (D (v (q t) t, 1)) t :=
      chain (fun s => (q s, s)) _ rfl (hq.prodMk (hasDerivAt_id t))
    have htime : HasDerivAt (v (q t) ·) (D (0, 1)) t :=
      chain (fun s => (q t, s)) _ rfl ((hasDerivAt_const t (q t)).prodMk (hasDerivAt_id t))
    have hspaceMap : HasFDerivAt (fun y : VortexTube.X => (y, t))
        ((ContinuousLinearMap.id ℝ VortexTube.X).prod (0 : VortexTube.X →L[ℝ] ℝ)) (q t) :=
      (hasFDerivAt_id (q t)).prodMk (hasFDerivAt_const t (q t))
    have hspace := (hd.hasFDerivAt.comp (q t) hspaceMap).fderiv
    have hpart : fderiv ℝ (v · t) (q t) (v (q t) t) = D (v (q t) t, 0) :=
      DFunLike.congr_fun hspace (v (q t) t)
    have he := heq (q t) t ht
    rw [htime.deriv, hpart] at he
    have hsplit : D (v (q t) t, 1) = D (0, 1) + D (v (q t) t, 0) := by
      rw [← map_add]
      simp
    rwa [hsplit, he] at hpath
  have dY (s : ℝ) (hs : s ∈ uIcc a b) : HasDerivAt Y (U s) s :=
    (hx s hs).sub (hz s hs)
  have dU (s : ℝ) (hs : s ∈ uIcc a b) : HasDerivAt U (-(A s)) s := by
    convert (accel x s hs (hx s hs)).sub (accel z s hs (hz s hs)) using 1 <;>
      first | rfl | (dsimp only [A]; abel)
  have dZ (s : ℝ) (hs : s ∈ uIcc a b) : HasDerivAt Z (τ s) s := by
    have dy : HasDerivAt (fun t => Inner.inner ℝ e (Y t)) (Inner.inner ℝ e (U s)) s := by
      simpa using HasDerivAt.inner ℝ (hasDerivAt_const s e) (dY s hs)
    have du : HasDerivAt (fun t => Inner.inner ℝ e (U t)) (-Inner.inner ℝ e (A s)) s := by
      simpa using HasDerivAt.inner ℝ (hasDerivAt_const s e) (dU s hs)
    convert (dy.smul (dU s hs)).sub (du.smul (dY s hs)) using 1 <;>
      first | rfl | (simp only [τ, smul_neg, neg_smul] <;> abel)
  have cY : ContinuousOn Y (uIcc a b) :=
    fun s hs => (dY s hs).continuousAt.continuousWithinAt
  have cA : ContinuousOn A (uIcc a b) := cp
  have cτ : ContinuousOn τ (uIcc a b) :=
    ((continuousOn_const.inner cA).smul cY).sub ((continuousOn_const.inner cY).smul cA)
  have he : (∫ s in a..b, τ s) = Z b - Z a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt dZ cτ.intervalIntegrable
  have htor (s : ℝ) :
      Inner.inner ℝ e (B s) • Y s - Inner.inner ℝ e (Y s) • B s = τ s := by
    simp only [B, τ, inner_sub_right, real_inner_smul_right, sub_smul, smul_sub, smul_smul,
      mul_comm (κ s) (Inner.inner ℝ e (Y s))] <;> abel
  have hL : L = ‖e‖ ^ 2 • U b - Inner.inner ℝ e (U b) • e := by
    have hi : (∫ s in a..b, Inner.inner ℝ e (B s) • Y s - Inner.inner ℝ e (Y s) • B s) =
        ∫ s in a..b, τ s := intervalIntegral.integral_congr (fun s _ => htor s)
    dsimp only [L]
    rw [hi, he]
    calc
      Z a + (Z b - Z a) = Z b := by abel
      _ = _ := by
        change Inner.inner ℝ e e • U b - Inner.inner ℝ e (U b) • e = _
        rw [real_inner_self_eq_norm_sq]
  have hsq : ‖L‖ ^ 2 = ‖e‖ ^ 4 * ‖U b‖ ^ 2 - ‖e‖ ^ 2 * (Inner.inner ℝ e (U b)) ^ 2 := by
    calc
      ‖L‖ ^ 2 = Inner.inner ℝ L L := by rw [real_inner_self_eq_norm_sq]
      _ = _ := by
        rw [hL]
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_comm (U b) e, real_inner_self_eq_norm_sq]
        ring
  have hnY : 0 < ‖Y b‖ := hn
  have hnum : HasDerivAt (fun s => Inner.inner ℝ (Y s) (U s))
      (‖U b‖ ^ 2 - Inner.inner ℝ (Y b) (A b)) b := by
    simpa only [real_inner_self_eq_norm_sq, inner_neg_right, sub_eq_add_neg, add_comm] using
      HasDerivAt.inner ℝ (dY b right_mem_uIcc) (dU b right_mem_uIcc)
  have dr := VortexTube.tangent_norm_rate (dY b right_mem_uIcc) hnY
  convert hnum.div (dr.pow 2) (pow_ne_zero 2 hnY.ne') using 1 <;>
    first | rfl | (simp only [hsq, α, e, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
                   field_simp [hnY.ne'] <;> ring)
```
