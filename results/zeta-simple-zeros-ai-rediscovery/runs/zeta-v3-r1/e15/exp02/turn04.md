```lean
namespace PairPoleExtension

open MeasureTheory Filter Metric Set
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000

def J (ℓ : ℝ) (z : ℂ) : ℂ :=
  ∫ r : ℝ in 0..ℓ, Complex.exp (-z * (r : ℂ))

private theorem integral_deriv {F G : ℂ → ℝ → ℂ} {ℓ : ℝ} (z : ℂ)
    (hF : ∀ x, Continuous (F x))
    (hG : Continuous (fun p : ℂ × ℝ => G p.1 p.2))
    (hd : ∀ x r, HasDerivAt (fun y => F y r) (G x r) x) :
    HasDerivAt (fun x => ∫ r : ℝ in 0..ℓ, F x r) (∫ r : ℝ in 0..ℓ, G z r) z := by
  let K := closedBall z 1 ×ˢ uIcc (0 : ℝ) ℓ
  have hK : IsCompact K := (isCompact_closedBall z 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  have hs : ball z 1 ∈ 𝓝 z := ball_mem_nhds _ (by norm_num)
  have hc : Continuous (G z) :=
    hG.comp (show Continuous (fun r : ℝ => (z, r)) by fun_prop)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => C) hs
    (Eventually.of_forall fun x => (hF x).aestronglyMeasurable)
    ((hF z).intervalIntegrable _ _) hc.aestronglyMeasurable ?_
    intervalIntegrable_const ?_).2
  · exact Eventually.of_forall fun r hr x hx =>
      hC (x, r) ⟨ball_subset_closedBall hx, hr.1.le, hr.2⟩
  · exact Eventually.of_forall fun r _ x _ => hd x r

theorem J_analytic (ℓ : ℝ) (z : ℂ) : AnalyticAt ℂ (J ℓ) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  apply Eventually.of_forall
  intro w
  apply HasDerivAt.differentiableAt
  apply integral_deriv (ℓ := ℓ) w
    (F := fun x r => Complex.exp (-x * (r : ℂ)))
    (G := fun x r => Complex.exp (-x * (r : ℂ)) * (-1 * (r : ℂ)))
  · intro x
    fun_prop
  · fun_prop
  · intro x r
    have h : HasDerivAt (fun y : ℂ => -y * (r : ℂ)) (-1 * (r : ℂ)) x :=
      (hasDerivAt_id x).neg.mul_const (r : ℂ)
    exact (Complex.hasDerivAt_exp _).comp x h

def extension (A B ℓ : ℝ) (p : ℂ × ℂ) : ℂ :=
  Complex.exp (-p.1 * (A : ℂ) - p.2 * (B : ℂ)) * J ℓ (p.1 + p.2)

theorem jointly_analytic (A B ℓ : ℝ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (extension A B ℓ) p := by
  have hf : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1) p :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
  have hs : AnalyticAt ℂ (fun q : ℂ × ℂ => q.2) p :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _
  let g := fun q : ℂ × ℂ => -q.1 * (A : ℂ) - q.2 * (B : ℂ)
  have hg : AnalyticAt ℂ g p :=
    (hf.neg.mul analyticAt_const).sub (hs.mul analyticAt_const)
  have he : AnalyticAt ℂ (Complex.exp ∘ g) p := by
    apply AnalyticAt.comp
    · exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
        (Eventually.of_forall fun x => (Complex.hasDerivAt_exp x).differentiableAt)
    · exact hg
  have hj : AnalyticAt ℂ (J ℓ ∘ (fun q : ℂ × ℂ => q.1 + q.2)) p := by
    apply AnalyticAt.comp
    · apply J_analytic
    · exact hf.add hs
  exact he.mul hj

theorem extension_eq_integral (A B ℓ : ℝ) (α β : ℂ) :
    extension A B ℓ (α, β) = ∫ r : ℝ in 0..ℓ,
      Complex.exp (-α * ((A : ℂ) + r) - β * ((B : ℂ) + r)) := by
  unfold extension J
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  change Complex.exp (-α * (A : ℂ) - β * (B : ℂ)) *
    Complex.exp (-(α + β) * (r : ℂ)) = _
  rw [← Complex.exp_add]
  congr 1
  ring

theorem on_hyperplane (A B ℓ : ℝ) (α : ℂ) :
    extension A B ℓ (α, -α) = (ℓ : ℂ) * Complex.exp (-α * A + α * B) := by
  have hJ : J ℓ 0 = (ℓ : ℂ) := by
    simp [J, intervalIntegral.integral_const, Algebra.smul_def]
  change Complex.exp (-α * (A : ℂ) - -α * (B : ℂ)) * J ℓ (α + -α) = _
  rw [add_neg_cancel, hJ, show -α * (A : ℂ) - -α * (B : ℂ) =
    -α * (A : ℂ) + α * (B : ℂ) by ring, mul_comm]

private theorem J_mul (ℓ : ℝ) (z : ℂ) :
    J ℓ z * z = 1 - Complex.exp (-z * (ℓ : ℂ)) := by
  let f := fun r : ℝ => Complex.exp (-z * (r : ℂ))
  have hd (r : ℝ) : HasDerivAt f (-z * f r) r := by
    have h : HasDerivAt (fun y : ℂ => -z * y) (-z * 1) (r : ℂ) :=
      (hasDerivAt_id (r : ℂ)).const_mul (-z)
    rw [mul_comm (-z) (f r)]
    simpa only [mul_one] using ((Complex.hasDerivAt_exp _).comp (r : ℂ) h).comp_ofReal
  have hc : Continuous (fun r => -z * f r) := by dsimp [f]; fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := ℓ) (fun r _ => hd r) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, show f 0 = 1 by simp [f]] at hi
  change (∫ r : ℝ in 0..ℓ, f r) * z = 1 - f ℓ
  linear_combination -hi

private theorem product_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a b : ℂ) :
    (u : ℂ) ^ a * (v : ℂ) ^ b =
      Complex.exp (a * (Real.log u : ℂ) + b * (Real.log v : ℂ)) := by
  have hU : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have hV : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [Complex.cpow_def_of_ne_zero hU, Complex.cpow_def_of_ne_zero hV,
    ← Complex.exp_add, ← Complex.ofReal_log hu.le, ← Complex.ofReal_log hv.le]
  congr 1
  ring

theorem pair_quotient {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (L : ℝ)
    {α β : ℂ} (hz : α + β ≠ 0) :
    ((u : ℂ)^(-α) * (v : ℂ)^(-β) -
      Complex.exp (-(L : ℂ)*(α+β)) * ((u : ℂ)^β * (v : ℂ)^α)) / (α+β) =
      extension (Real.log u) (Real.log v) (L - Real.log (u*v)) (α,β) := by
  rw [product_eq hu hv, product_eq hu hv, Real.log_mul hu.ne' hv.ne']
  apply (div_eq_iff hz).mpr
  unfold extension
  dsimp only
  rw [mul_assoc, J_mul, mul_sub, mul_one, ← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 2 <;> congr 1 <;> ring

theorem reduced_pair_length {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    {T t : ℝ} (hT : 0 < T) (ht : T ≤ t)
    (hhT : (h : ℝ) ≤ T^(499/1000 : ℝ)) (hkT : (k : ℝ) ≤ T^(499/1000 : ℝ)) :
    (2/1000 : ℝ)*Real.log T - Real.log (2*Real.pi) ≤
      Real.log (t/(2*Real.pi)) -
        Real.log (((k / Nat.gcd h k : ℕ) : ℝ) * ((h / Nat.gcd h k : ℕ) : ℝ)) := by
  have hg : 0 < Nat.gcd h k := Nat.gcd_pos_of_pos_left k hh
  have hu : 0 < k / Nat.gcd h k := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right h k)) hg
  have hv : 0 < h / Nat.gcd h k := Nat.div_pos (Nat.le_of_dvd hh (Nat.gcd_dvd_left h k)) hg
  have hu' : 0 < ((k / Nat.gcd h k : ℕ) : ℝ) := by exact_mod_cast hu
  have hv' : 0 < ((h / Nat.gcd h k : ℕ) : ℝ) := by exact_mod_cast hv
  have h₁ := Real.log_le_log hu' ((show ((k / Nat.gcd h k : ℕ) : ℝ) ≤ k by
    exact_mod_cast Nat.div_le_self k (Nat.gcd h k)).trans hkT)
  have h₂ := Real.log_le_log hv' ((show ((h / Nat.gcd h k : ℕ) : ℝ) ≤ h by
    exact_mod_cast Nat.div_le_self h (Nat.gcd h k)).trans hhT)
  rw [Real.log_rpow hT] at h₁ h₂
  rw [Real.log_div (hT.trans_le ht).ne' (by positivity), Real.log_mul hu'.ne' hv'.ne']
  linarith only [Real.log_le_log hT ht, h₁, h₂]

end
end PairPoleExtension

#check dslope_same
#check dslope_of_ne
#check (show _ from by first | exact @slope_def_field | exact ())
#check (show _ from by first | exact @Convex.norm_image_sub_le_of_norm_deriv_le | exact ())
#check (show _ from by first | exact @Metric.closedBall_subset_closedBall' | exact ())
```
