```lean
open CircleCascade in
/-- The signed radial pressure work controls logarithmic vorticity growth.
Here `Hq` is the pressure Hessian applied to the transported vector `q`;
`K` is the squared turning rate minus the directional pressure Hessian.
The square remainder is retained, so no absolute pressure bound is needed. -/
theorem signed_jacobi_pressure_budget
    {q w Hq : ℝ → X} {l b T : ℝ} (β : ℝ) (hlb : l ≤ b) (hb : b < T)
    (hq : ∀ s ∈ uIcc l b, HasDerivAt q (w s) s)
    (hw : ∀ s ∈ uIcc l b, HasDerivAt w (-Hq s) s)
    (hn : ∀ s ∈ uIcc l b, 0 < ‖q s‖)
    (cH : ContinuousOn Hq (uIcc l b)) :
    let a := fun s => Inner.inner ℝ (q s) (w s) / ‖q s‖ ^ 2
    let K := fun s => (‖w s‖ ^ 2 - Inner.inner ℝ (q s) (Hq s)) / ‖q s‖ ^ 2 - a s ^ 2
    let Y := fun s => Real.log ‖q s‖ + β * Real.log (T - s)
    (∫ s in l..b, (T - s) * K s - β * (β + 1) / (T - s)) =
      (T - b) * a b - (T - l) * a l + (2 * β + 1) * (Y b - Y l) +
        ∫ s in l..b, ((T - s) * a s - β) ^ 2 / (T - s) := by
  let a := fun s => Inner.inner ℝ (q s) (w s) / ‖q s‖ ^ 2
  let K := fun s => (‖w s‖ ^ 2 - Inner.inner ℝ (q s) (Hq s)) / ‖q s‖ ^ 2 - a s ^ 2
  let Y := fun s => Real.log ‖q s‖ + β * Real.log (T - s)
  let F := fun s => (T - s) * a s + (2 * β + 1) * Y s
  change (∫ s in l..b, (T - s) * K s - β * (β + 1) / (T - s)) =
    (T - b) * a b - (T - l) * a l + (2 * β + 1) * (Y b - Y l) +
      ∫ s in l..b, ((T - s) * a s - β) ^ 2 / (T - s)
  have hr (s : ℝ) (hs : s ∈ uIcc l b) : 0 < T - s := by
    rw [uIcc_of_le hlb] at hs
    exact sub_pos.mpr (hs.2.trans_lt hb)
  have cq : ContinuousOn q (uIcc l b) :=
    fun s hs => (hq s hs).continuousAt.continuousWithinAt
  have cw : ContinuousOn w (uIcc l b) :=
    fun s hs => (hw s hs).continuousAt.continuousWithinAt
  have nz (s : ℝ) (hs : s ∈ uIcc l b) : ‖q s‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (hn s hs).ne'
  have ca : ContinuousOn a (uIcc l b) := (cq.inner cw).div (cq.norm.pow 2) nz
  have cK : ContinuousOn K (uIcc l b) :=
    (((cw.norm.pow 2).sub (cq.inner cH)).div (cq.norm.pow 2) nz).sub (ca.pow 2)
  have cr : ContinuousOn (fun s : ℝ => T - s) (uIcc l b) :=
    continuousOn_const.sub continuousOn_id
  have ce : ContinuousOn (fun s => (T - s) * K s - β * (β + 1) / (T - s)) (uIcc l b) :=
    (cr.mul cK).sub (continuousOn_const.div cr (fun s hs => (hr s hs).ne'))
  have cp : ContinuousOn (fun s => ((T - s) * a s - β) ^ 2 / (T - s)) (uIcc l b) :=
    (((cr.mul ca).sub continuousOn_const).pow 2).div cr (fun s hs => (hr s hs).ne')
  have dF (s : ℝ) (hs : s ∈ uIcc l b) : HasDerivAt F
      (((T - s) * K s - β * (β + 1) / (T - s)) -
        ((T - s) * a s - β) ^ 2 / (T - s)) s := by
    have dn := VortexTube.tangent_norm_rate (hq s hs) (hn s hs)
    have dn₂ : HasDerivAt (fun t => ‖q t‖ ^ 2) (2 * Inner.inner ℝ (q s) (w s)) s := by
      convert dn.pow 2 using 1 <;> first | rfl | (norm_num <;> field_simp [(hn s hs).ne'] <;> ring)
    have di : HasDerivAt (fun t => Inner.inner ℝ (q t) (w t))
        (‖w s‖ ^ 2 - Inner.inner ℝ (q s) (Hq s)) s := by
      simpa [real_inner_self_eq_norm_sq, sub_eq_add_neg, add_comm] using
        HasDerivAt.inner ℝ (hq s hs) (hw s hs)
    have da : HasDerivAt a (K s - a s ^ 2) s := by
      convert di.div dn₂ (nz s hs) using 1 <;>
        first | rfl | (dsimp only [a, K]; field_simp [(hn s hs).ne'] <;> ring)
    have dl : HasDerivAt (fun t => Real.log ‖q t‖) (a s) s := by
      convert dn.log (hn s hs).ne' using 1 <;>
        first | rfl | (dsimp only [a]; field_simp [(hn s hs).ne'] <;> ring)
    have dr : HasDerivAt (fun t : ℝ => T - t) (-1) s := by
      convert (hasDerivAt_const s T).sub (hasDerivAt_id s) using 1 <;>
        first | rfl | norm_num [Pi.sub_def, id]
    have dY := dl.add ((dr.log (hr s hs).ne').const_mul β)
    convert (dr.mul da).add (dY.const_mul (2 * β + 1)) using 1 <;>
      first | rfl | (field_simp [(hr s hs).ne'] <;> ring)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt dF (ce.sub cp).intervalIntegrable
  rw [intervalIntegral.integral_sub ce.intervalIntegrable cp.intervalIntegrable] at he
  dsimp only [F] at he
  linear_combination he
```
