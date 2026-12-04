```lean
namespace VortexTube

abbrev TubeX := EuclideanSpace ℝ (Fin 3)

theorem cutoff_line_balance {w ξ wq ξq : ℝ → TubeX} {χ χq : ℝ → ℝ} {a b : ℝ}
    (hw : ∀ q ∈ uIcc a b, HasDerivAt w (wq q) q)
    (hξ : ∀ q ∈ uIcc a b, HasDerivAt ξ (ξq q) q)
    (hχ : ∀ q ∈ uIcc a b, HasDerivAt χ (χq q) q)
    (cwq : ContinuousOn wq (uIcc a b)) (cξq : ContinuousOn ξq (uIcc a b))
    (cχq : ContinuousOn χq (uIcc a b)) :
    (∫ q in a..b, χ q * Inner.inner ℝ (wq q) (ξ q)) =
      χ b * Inner.inner ℝ (w b) (ξ b) - χ a * Inner.inner ℝ (w a) (ξ a) -
        ∫ q in a..b, Inner.inner ℝ (w q) (χq q • ξ q + χ q • ξq q) := by
  let F := fun q => χ q * Inner.inner ℝ (w q) (ξ q)
  let A := fun q => χ q * Inner.inner ℝ (wq q) (ξ q)
  let C := fun q => Inner.inner ℝ (w q) (χq q • ξ q + χ q • ξq q)
  have cw : ContinuousOn w (uIcc a b) :=
    fun q hq => (hw q hq).continuousAt.continuousWithinAt
  have cξ : ContinuousOn ξ (uIcc a b) :=
    fun q hq => (hξ q hq).continuousAt.continuousWithinAt
  have cχ : ContinuousOn χ (uIcc a b) :=
    fun q hq => (hχ q hq).continuousAt.continuousWithinAt
  have cA : ContinuousOn A (uIcc a b) := cχ.mul (cwq.inner cξ)
  have cC : ContinuousOn C (uIcc a b) := cw.inner ((cχq.smul cξ).add (cχ.smul cξq))
  have hd (q : ℝ) (hq : q ∈ uIcc a b) : HasDerivAt F (A q + C q) q := by
    dsimp [F, A, C]
    simp only [inner_add_right, real_inner_smul_right]
    convert (hχ q hq).mul (HasDerivAt.inner ℝ (hw q hq) (hξ q hq)) using 1 <;> ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) hd (cA.add cC).intervalIntegrable
  rw [intervalIntegral.integral_add cA.intervalIntegrable cC.intervalIntegrable] at he
  change (∫ q in a..b, A q) = F b - F a - ∫ q in a..b, C q
  linarith only [he]

theorem unit_tangent_orthogonal {ξ : ℝ → TubeX} {η : TubeX} {q : ℝ}
    (hξ : HasDerivAt ξ η q) (hu : ∀ᶠ s in nhds q, ‖ξ s‖ = 1) :
    Inner.inner ℝ (ξ q) η = 0 := by
  have he : (fun s => ‖ξ s‖ ^ 2) =ᶠ[nhds q] (fun _ => (1 : ℝ)) :=
    hu.mono (fun s hs => by simp [hs])
  have hc : HasDerivAt (fun s => ‖ξ s‖ ^ 2) 0 q :=
    (hasDerivAt_const q (1 : ℝ)).congr_of_eventuallyEq he
  linarith only [hξ.norm_sq.unique hc]

theorem cutoff_cost_sq (ξ η : TubeX) (d f : ℝ)
    (hu : ‖ξ‖ = 1) (ho : Inner.inner ℝ ξ η = 0) :
    ‖d • ξ + f • η‖ ^ 2 = d ^ 2 + f ^ 2 * ‖η‖ ^ 2 := by
  have hr : Inner.inner ℝ η ξ = 0 := (real_inner_comm ξ η).trans ho
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ho, hr, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu]
  ring

theorem cutoff_moment {χ d : ℝ → ℝ} {S : ℝ}
    (hχ : ∀ q ∈ uIcc 0 S, HasDerivAt χ (d q) q)
    (cd : ContinuousOn d (uIcc 0 S)) (h₀ : χ 0 = 0) (hS : χ S = 0) :
    (∫ q in 0..S, (S / 2 - q) * d q) = ∫ q in 0..S, χ q := by
  have cχ : ContinuousOn χ (uIcc 0 S) :=
    fun q hq => (hχ q hq).continuousAt.continuousWithinAt
  have cm : ContinuousOn (fun q : ℝ => (S / 2 - q) * d q) (uIcc 0 S) :=
    (continuousOn_const.sub continuousOn_id).mul cd
  have hd (q : ℝ) (hq : q ∈ uIcc 0 S) :
      HasDerivAt (fun x => (S / 2 - x) * χ x) ((S / 2 - q) * d q - χ q) q := by
    have hm : HasDerivAt (fun x : ℝ => S / 2 - x) (-1) q := by
      simpa only [zero_sub] using (hasDerivAt_const q (S / 2)).sub (hasDerivAt_id q)
    convert hm.mul (hχ q hq) using 1 <;> first | rfl | (dsimp; ring)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cm.sub cχ).intervalIntegrable
  rw [intervalIntegral.integral_sub cm.intervalIntegrable cχ.intervalIntegrable] at he
  simpa only [hS, h₀, mul_zero, sub_zero, sub_eq_zero] using he

theorem centered_second_moment (S : ℝ) :
    (∫ q in 0..S, (S / 2 - q) ^ 2) = S ^ 3 / 12 := by
  have hd (q : ℝ) (_ : q ∈ uIcc 0 S) :
      HasDerivAt (fun x : ℝ => (-1 / 3 : ℝ) * (S / 2 - x) ^ 3) ((S / 2 - q) ^ 2) q := by
    have hm : HasDerivAt (fun x : ℝ => S / 2 - x) (-1) q := by
      simpa only [zero_sub] using (hasDerivAt_const q (S / 2)).sub (hasDerivAt_id q)
    convert (hm.pow 3).const_mul (-1 / 3 : ℝ) using 1 <;> first | rfl | (dsimp; ring)
  have hc : Continuous (fun q : ℝ => (S / 2 - q) ^ 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

end VortexTube
```
