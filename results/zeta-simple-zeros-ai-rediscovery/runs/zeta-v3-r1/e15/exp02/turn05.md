```lean
namespace PairPole

open MeasureTheory Filter Metric Set
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000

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
      diagonal (Real.log u) (Real.log v) (L - Real.log (u*v)) α β := by
  rw [product_eq hu hv, product_eq hu hv, Real.log_mul hu.ne' hv.ne']
  simpa only [sub_eq_add_neg, neg_mul] using cancellation (Real.log u) (Real.log v) L hz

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

def J (ℓ : ℝ) (z : ℂ) : ℂ :=
  ∫ r : ℝ in 0..ℓ, Complex.exp (-z * (r : ℂ))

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

private theorem factor (A B ℓ : ℝ) (α β : ℂ) :
    diagonal A B ℓ α β = Complex.exp (-α * (A : ℂ) - β * (B : ℂ)) * J ℓ (α + β) := by
  unfold diagonal J
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  change Complex.exp (-α * ((A : ℂ) + r) - β * ((B : ℂ) + r)) =
    Complex.exp (-α * (A : ℂ) - β * (B : ℂ)) * Complex.exp (-(α + β) * (r : ℂ))
  rw [← Complex.exp_add]
  congr 1
  ring

theorem jointly_analytic (A B ℓ : ℝ) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => diagonal A B ℓ q.1 q.2) p := by
  simp_rw [factor]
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

theorem on_hyperplane (A B ℓ : ℝ) (α : ℂ) :
    diagonal A B ℓ α (-α) = (ℓ : ℂ) * Complex.exp (-α * A + α * B) := by
  have hJ : J ℓ 0 = (ℓ : ℂ) := by
    simp [J, intervalIntegral.integral_const, Algebra.smul_def]
  rw [factor, add_neg_cancel, hJ, show -α * (A : ℂ) - -α * (B : ℂ) =
    -α * (A : ℂ) + α * (B : ℂ) by ring, mul_comm]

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

theorem dslope_bound {E : ℂ → ℂ} {a b : ℂ} {R D : ℝ} (hR : 0 < R)
    (ha : a ∈ closedBall 0 R) (hb : b ∈ closedBall 0 R)
    (hE : ∀ w ∈ closedBall (0 : ℂ) (2*R), AnalyticAt ℂ E w)
    (hbound : ∀ w ∈ closedBall (0 : ℂ) (2*R), ‖E w‖ ≤ D) :
    ‖dslope E a b‖ ≤ D / R := by
  have hsub {w : ℂ} (hw : w ∈ closedBall 0 R) :
      closedBall w R ⊆ closedBall 0 (2*R) := by
    apply closedBall_subset_closedBall'
    linarith only [mem_closedBall.mp hw]
  have hdif (w : ℂ) (hw : w ∈ closedBall 0 R) : DifferentiableAt ℂ E w :=
    (hE w (hsub hw (mem_closedBall_self hR.le))).differentiableAt
  have hd (w : ℂ) (hw : w ∈ closedBall 0 R) : ‖deriv E w‖ ≤ D / R := by
    have hcl : closure (ball w R) ⊆ closedBall w R :=
      closure_minimal ball_subset_closedBall isClosed_closedBall
    have hc : DiffContOnCl ℂ E (ball w R) :=
      ⟨fun x hx => (hE x (hsub hw (ball_subset_closedBall hx))).differentiableAt.differentiableWithinAt,
       fun x hx => (hE x (hsub hw (hcl hx))).continuousAt.continuousWithinAt⟩
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hc
      (fun x hx => hbound x (hsub hw (mem_closedBall.mpr (mem_sphere.mp hx).le)))
  by_cases hab : b = a
  · subst b
    simpa only [dslope_same] using hd a ha
  · rw [dslope_of_ne E hab, slope_def_field, norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hab))).mpr
    exact Convex.norm_image_sub_le_of_norm_deriv_le hdif hd
      (by first | exact convex_closedBall _ _ | exact convex_closedBall ℝ _ _) ha hb

theorem dslope_eq_dual_quotient {E : ℂ → ℂ} {α β : ℂ}
    (hE : E (-α) = 0) (hz : α + β ≠ 0) :
    dslope E (-α) β = E β / (α + β) := by
  have hn : β ≠ -α := by
    intro he
    exact hz (by rw [he, add_neg_cancel])
  rw [dslope_of_ne E hn, slope_def_field, hE, sub_zero, sub_neg_eq_add, add_comm β α]

end

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

end PairPole
```
