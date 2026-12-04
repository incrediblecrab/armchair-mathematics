```lean
namespace PairPole

open MeasureTheory

noncomputable section

def wave (A B : ℝ) (α β : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (-α * ((A : ℂ) + r) - β * ((B : ℂ) + r))

def diagonal (A B ℓ : ℝ) (α β : ℂ) : ℂ :=
  ∫ r : ℝ in 0..ℓ, wave A B α β r

private theorem wave_deriv (A B : ℝ) (α β : ℂ) (r : ℝ) :
    HasDerivAt (wave A B α β) (-(α + β) * wave A B α β r) r := by
  have h := (((hasDerivAt_id (r : ℂ)).const_add (A : ℂ)).const_mul (-α)).sub
    (((hasDerivAt_id (r : ℂ)).const_add (B : ℂ)).const_mul β)
  have he := (Complex.hasDerivAt_exp _).comp (r : ℂ) h
  convert he.comp_ofReal using 1 <;> simp [wave, Function.comp_def] <;> ring

theorem cancellation (A B L : ℝ) {α β : ℂ} (hz : α + β ≠ 0) :
    (Complex.exp (-α * A - β * B) -
      Complex.exp (-(L : ℂ) * (α + β)) * Complex.exp (β * A + α * B)) /
      (α + β) = diagonal A B (L - (A + B)) α β := by
  let ℓ := L - (A + B)
  have hw : Continuous (wave A B α β) :=
    continuous_iff_continuousAt.mpr fun r => (wave_deriv A B α β r).continuousAt
  have hc : Continuous (fun r : ℝ => -(α + β) * wave A B α β r) :=
    continuous_const.mul hw
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := ℓ) (fun r _ => wave_deriv A B α β r)
    (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hi
  have h₀ : wave A B α β 0 = Complex.exp (-α * A - β * B) := by simp [wave]
  have hℓ : wave A B α β ℓ =
      Complex.exp (-(L : ℂ) * (α + β)) * Complex.exp (β * A + α * B) := by
    rw [← Complex.exp_add]
    unfold wave
    congr 1
    push_cast [ℓ]
    ring
  rw [h₀, hℓ] at hi
  apply (div_eq_iff hz).mpr
  change _ = (∫ r : ℝ in 0..ℓ, wave A B α β r) * (α + β)
  linear_combination hi

theorem log_length_bound {T t u v : ℝ} (hT : 0 < T) (ht : T ≤ t)
    (hu : 0 < u) (hv : 0 < v)
    (huT : u ≤ T ^ (499 / 1000 : ℝ)) (hvT : v ≤ T ^ (499 / 1000 : ℝ)) :
    (2 / 1000 : ℝ) * Real.log T - Real.log (2 * Real.pi) ≤
      Real.log (t / (2 * Real.pi)) - Real.log (u * v) := by
  have h₁ := Real.log_le_log hu huT
  have h₂ := Real.log_le_log hv hvT
  rw [Real.log_rpow hT] at h₁ h₂
  rw [Real.log_div (hT.trans_le ht).ne' (by positivity), Real.log_mul hu.ne' hv.ne']
  linarith only [Real.log_le_log hT ht, h₁, h₂]

end
end PairPole

#check (show _ from by first | exact @intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le | exact ())
#check (show _ from by first | exact @hasDerivAt_integral_of_dominated_loc_of_deriv_le | exact ())
#check (show _ from by first | exact @intervalIntegral.hasDerivAt_integral_of_contDiffOn | exact ())
```
