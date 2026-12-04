```lean
namespace PairPole

open MeasureTheory Filter Metric Set
open scoped Topology

noncomputable section

def wave (A B : ℝ) (α β : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (-α * ((A : ℂ) + r) - β * ((B : ℂ) + r))

def diagonal (A B ℓ : ℝ) (α β : ℂ) : ℂ :=
  ∫ r : ℝ in 0..ℓ, wave A B α β r

private theorem wave_deriv (A B : ℝ) (α β : ℂ) (r : ℝ) :
    HasDerivAt (wave A B α β) (-(α + β) * wave A B α β r) r := by
  have h : HasDerivAt (fun z : ℂ => -α * ((A : ℂ) + z) - β * ((B : ℂ) + z))
      (-α * 1 - β * 1) (r : ℂ) :=
    (((hasDerivAt_id (r : ℂ)).const_add (A : ℂ)).const_mul (-α)).sub
      (((hasDerivAt_id (r : ℂ)).const_add (B : ℂ)).const_mul β)
  rw [show -(α + β) * wave A B α β r =
      Complex.exp (-α * ((A : ℂ) + r) - β * ((B : ℂ) + r)) * (-α * 1 - β * 1) by
    unfold wave
    ring]
  exact ((Complex.hasDerivAt_exp _).comp (r : ℂ) h).comp_ofReal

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

private theorem integral_deriv {F G : ℂ → ℝ → ℂ} {ℓ : ℝ} (z : ℂ)
    (hF : ∀ x, Continuous (F x))
    (hG : Continuous (fun p : ℂ × ℝ => G p.1 p.2))
    (hd : ∀ x t, HasDerivAt (fun y => F y t) (G x t) x) :
    HasDerivAt (fun x => ∫ t : ℝ in 0..ℓ, F x t) (∫ t : ℝ in 0..ℓ, G z t) z := by
  let K := closedBall z 1 ×ˢ uIcc (0 : ℝ) ℓ
  have hK : IsCompact K := (isCompact_closedBall z 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  have hs : ball z 1 ∈ 𝓝 z := ball_mem_nhds _ (by norm_num)
  have hGz : Continuous (G z) :=
    hG.comp (show Continuous (fun t : ℝ => (z, t)) by fun_prop)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => C) hs
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable)
    ((hF z).intervalIntegrable _ _) hGz.aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · exact Eventually.of_forall fun t ht x hx =>
      hC (x, t) ⟨ball_subset_closedBall hx, ht.1.le, ht.2⟩
  · exact Eventually.of_forall fun t _ x _ => hd x t

private theorem affine_integral {F G : ℂ → ℝ → ℂ} {ℓ : ℝ} (d z : ℂ)
    (hF : ∀ x, Continuous (F x))
    (hG : Continuous (fun p : ℂ × ℝ => G p.1 p.2))
    (hd : ∀ x t, HasDerivAt (fun y => F y t) (G x t) x) :
    ShiftCauchy.affine d (fun x => ∫ t : ℝ in 0..ℓ, F x t) z =
      ∫ t : ℝ in 0..ℓ, F z t + d * G z t := by
  have hc : Continuous (fun t => d * G z t) :=
    continuous_const.mul (hG.comp (show Continuous (fun t : ℝ => (z, t)) by fun_prop))
  rw [ShiftCauchy.affine, (integral_deriv (ℓ := ℓ) z hF hG hd).deriv,
    intervalIntegral.integral_add ((hF z).intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]

private theorem wave_right (A B : ℝ) (α β : ℂ) (r : ℝ) :
    HasDerivAt (fun y => wave A B α y r) (-((B : ℂ) + r) * wave A B α β r) β := by
  let a : ℂ := -α * ((A : ℂ) + r)
  let b : ℂ := (B : ℂ) + r
  have h : HasDerivAt (fun y : ℂ => a - y*b) (0 - 1*b) β :=
    (hasDerivAt_const β a).sub ((hasDerivAt_id β).mul_const b)
  change HasDerivAt (fun y : ℂ => Complex.exp (a - y*b)) (-b * Complex.exp (a - β*b)) β
  rw [show -b * Complex.exp (a - β*b) = Complex.exp (a - β*b) * (0 - 1*b) by ring]
  exact (Complex.hasDerivAt_exp _).comp β h

private theorem wave_left (A B : ℝ) (β α : ℂ) (r : ℝ) :
    HasDerivAt (fun x => wave A B x β r) (-((A : ℂ) + r) * wave A B α β r) α := by
  let a : ℂ := (A : ℂ) + r
  let b : ℂ := β * ((B : ℂ) + r)
  have h : HasDerivAt (fun x : ℂ => -x*a - b) ((-1)*a) α :=
    ((hasDerivAt_id α).neg.mul_const a).sub_const b
  change HasDerivAt (fun x : ℂ => Complex.exp (-x*a - b)) (-a * Complex.exp (-α*a - b)) α
  rw [show -a * Complex.exp (-α*a - b) = Complex.exp (-α*a - b) * ((-1)*a) by ring]
  exact (Complex.hasDerivAt_exp _).comp α h

private theorem affine_right (A B ℓ : ℝ) (d α β : ℂ) :
    ShiftCauchy.affine d (fun y => diagonal A B ℓ α y) β =
      ∫ r : ℝ in 0..ℓ, (1 - d * ((B : ℂ) + r)) * wave A B α β r := by
  have h := affine_integral (ℓ := ℓ) d β
    (F := fun y r => wave A B α y r)
    (G := fun y r => -((B : ℂ) + r) * wave A B α y r)
    (by intro y; unfold wave; fun_prop) (by unfold wave; fun_prop) (wave_right A B α)
  refine h.trans (intervalIntegral.integral_congr ?_)
  intro r _
  ring

theorem mixed_eq (A B ℓ : ℝ) (d α β : ℂ) :
    ShiftCauchy.mixed d (fun p => diagonal A B ℓ p.1 p.2) α β =
      ∫ r : ℝ in 0..ℓ, (1 - d * ((A : ℂ) + r)) * (1 - d * ((B : ℂ) + r)) *
        wave A B α β r := by
  unfold ShiftCauchy.mixed
  simp_rw [affine_right]
  let q := fun r : ℝ => 1 - d * ((B : ℂ) + r)
  have h := affine_integral (ℓ := ℓ) d α
    (F := fun x r => q r * wave A B x β r)
    (G := fun x r => q r * (-((A : ℂ) + r) * wave A B x β r))
    (by intro x; dsimp [q, wave]; fun_prop) (by dsimp [q, wave]; fun_prop)
    (fun x r => (wave_left A B β x r).const_mul (q r))
  refine h.trans (intervalIntegral.integral_congr ?_)
  intro r _
  dsimp [q]
  ring

theorem mixed_at_zero (A B ℓ : ℝ) (d : ℂ) :
    ShiftCauchy.mixed d (fun p => diagonal A B ℓ p.1 p.2) 0 0 =
      ∫ r : ℝ in 0..ℓ, (1 - d * ((A : ℂ) + r)) * (1 - d * ((B : ℂ) + r)) := by
  simpa [wave] using mixed_eq A B ℓ d 0 0

end
end PairPole
```
