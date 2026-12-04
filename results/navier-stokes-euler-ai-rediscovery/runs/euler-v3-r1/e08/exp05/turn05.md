```lean
namespace MaterialTurn

open VortexTube

theorem turn_length_balance
    {S a b : ℝ} (hS : 0 ≤ S) (hab : a ≤ b)
    (Y w wq ξ ξq : ℝ → ℝ → X) (R : X ≃ₗᵢ[ℝ] X)
    (hY : ∀ q ∈ uIcc 0 S, ∀ t ∈ uIcc a b, HasDerivAt (Y q) (wq q t) t)
    (hn : ∀ q ∈ uIcc 0 S, ∀ t ∈ uIcc a b, 0 < ‖Y q t‖)
    (hdir : ∀ q ∈ uIcc 0 S, ∀ t ∈ uIcc a b, ξ q t = (‖Y q t‖)⁻¹ • Y q t)
    (hw : ∀ t ∈ uIcc a b, ∀ q ∈ uIcc 0 S,
      HasDerivAt (fun s => w s t) (wq q t) q)
    (hξ : ∀ t ∈ uIcc a b, ∀ q ∈ uIcc 0 S,
      HasDerivAt (fun s => ξ s t) (ξq q t) q)
    (cw : ∀ t ∈ uIcc a b, ContinuousOn (fun q => wq q t) (uIcc 0 S))
    (cξ : ∀ t ∈ uIcc a b, ContinuousOn (fun q => ξq q t) (uIcc 0 S))
    (wend : ∀ t ∈ uIcc a b, w S t = R (w 0 t))
    (ξend : ∀ t ∈ uIcc a b, ξ S t = R (ξ 0 t))
    (ha : IntegrableOn (fun q => ‖Y q a‖) (Ioc 0 S))
    (hb : IntegrableOn (fun q => ‖Y q b‖) (Ioc 0 S))
    (it : ∀ q ∈ uIcc 0 S, IntervalIntegrable
      (fun t => Inner.inner ℝ (wq q t) (ξ q t)) volume a b)
    (ip : Integrable (Function.uncurry (fun q t => Inner.inner ℝ (wq q t) (ξ q t)))
      ((volume.restrict (Ioc 0 S)).prod (volume.restrict (Ioc a b)))) :
    (∫ q in 0..S, ‖Y q b‖) - (∫ q in 0..S, ‖Y q a‖) =
      -(∫ t in a..b, ∫ q in 0..S, Inner.inner ℝ (w q t) (ξq q t)) := by
  let G := fun q t => Inner.inner ℝ (wq q t) (ξ q t)
  have time_step (q : ℝ) (hq : q ∈ uIcc 0 S) :
      (∫ t in a..b, G q t) = ‖Y q b‖ - ‖Y q a‖ := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ‖Y q t‖) _ (it q hq)
    intro t ht
    change HasDerivAt (fun s => ‖Y q s‖) (Inner.inner ℝ (wq q t) (ξ q t)) t
    rw [hdir q hq t ht, real_inner_smul_right, real_inner_comm (wq q t) (Y q t),
      mul_comm, ← div_eq_mul_inv]
    exact tangent_norm_rate (hY q hq t ht) (hn q hq t ht)
  have turn_step (t : ℝ) (ht : t ∈ uIcc a b) :
      (∫ q in 0..S, G q t) = -(∫ q in 0..S, Inner.inner ℝ (w q t) (ξq q t)) := by
    have he := line_integration_by_parts (hw t ht) (hξ t ht) (cw t ht) (cξ t ht)
    rw [wend t ht, ξend t ht, R.inner_map_map, sub_self, zero_sub] at he
    exact he
  simp only [intervalIntegral.integral_of_le hS, intervalIntegral.integral_of_le hab]
  rw [← integral_sub hb ha]
  calc
    _ = ∫ q in Ioc 0 S, ∫ t in Ioc a b, G q t := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro q hq
      have hq' : q ∈ uIcc 0 S := by
        rw [uIcc_of_le hS]
        exact ⟨hq.1.le, hq.2⟩
      simpa only [intervalIntegral.integral_of_le hab] using (time_step q hq').symm
    _ = ∫ t in Ioc a b, ∫ q in Ioc 0 S, G q t := integral_integral_swap ip
    _ = _ := by
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have ht' : t ∈ uIcc a b := by
        rw [uIcc_of_le hab]
        exact ⟨ht.1.le, ht.2⟩
      simpa only [intervalIntegral.integral_of_le hS] using turn_step t ht'

end MaterialTurn
```
