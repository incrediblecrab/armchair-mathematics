```lean
namespace DeletionProfile
open Filter Set
open scoped Topology
noncomputable section

def qSlope (v H w : ℝ) : ℝ :=
  -2 + (4-H)*v/20 + (401/5)*w/v

def highShare (v H w : ℝ) : ℝ :=
  (9*v + 3 + 2*qSlope v H w)/(12*v)

theorem slope_bounds {v H w : ℝ} (hv : 20 ≤ v) (hH : 7 ≤ H) (hH' : H ≤ 9)
    (hw : 0 ≤ w) (hw' : w ≤ 1/4) :
    -2-v/4 ≤ qSlope v H w ∧ qSlope v H w ≤ -3*v/20 := by
  have hp : 0 < v := by linarith
  have hlo : 0 ≤ (401/5 : ℝ)*w/v := by positivity
  have hhi : (401/5 : ℝ)*w/v ≤ 2 := by
    apply (div_le_iff₀ hp).mpr
    linarith
  unfold qSlope
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hH') hp.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hH) hp.le]

theorem share_bounds {v H w : ℝ} (hv : 20 ≤ v) (hH : 7 ≤ H) (hH' : H ≤ 9)
    (hw : 0 ≤ w) (hw' : w ≤ 1/4) :
    1/2 < highShare v H w ∧ highShare v H w < 3/4 := by
  obtain ⟨hl,hu⟩ := slope_bounds hv hH hH' hw hw'
  have hp : 0 < 12*v := by linarith
  unfold highShare
  constructor
  · apply (lt_div_iff₀ hp).mpr
    linarith
  · apply (div_lt_iff₀ hp).mpr
    linarith

theorem neutral_density_moments (v H w : ℝ) (hv : 0 < v) :
    let A := 40*v+1
    let B := 2*(1604*(v^2+w)-H*v^2)/(40*v)
    let C := 3*(37+4*highShare v H w)*v
    B-2*A = qSlope v H w ∧ 2*B-A-C = 0 := by
  dsimp only
  unfold highShare qSlope
  constructor <;> field_simp [hv.ne'] <;> ring

theorem barrier_slope {v q f f' : ℝ} (hv : 20 ≤ v)
    (hlo : -2-v/4 ≤ q) (hhi : q ≤ -3*v/20)
    (hstep : -40*v ≤ q*f - (40*v+1+q)*v*f') (hf : 800/3 < f) :
    f' < 0 := by
  have hv' : 0 < v := by linarith
  have ha : 0 < 40*v+1+q := by linarith
  have hq : q < 0 := by linarith
  have hbad : q*f < -40*v := calc
    q*f < q*(800/3) := mul_lt_mul_of_neg_left hf hq
    _ ≤ -40*v := by linarith
  by_contra! hc
  have := mul_nonneg (mul_nonneg ha.le hv'.le) hc
  linarith

theorem no_divergent_potential {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hc : Continuous (deriv f))
    (hstep : ∀ v : ℚ, 20 ≤ (v:ℝ) → ∃ q : ℝ,
      -2-(v:ℝ)/4 ≤ q ∧ q ≤ -3*(v:ℝ)/20 ∧
      -40*(v:ℝ) ≤ q*f v - (40*(v:ℝ)+1+q)*(v:ℝ)*deriv f v) :
    ¬ Tendsto f atTop atTop := by
  intro h∞
  obtain ⟨a, ha⟩ := eventually_atTop.1 (h∞.eventually (eventually_gt_atTop (800/3:ℝ)))
  let b := max 20 a
  have hd : AntitoneOn f (Ici b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hf.continuous.continuousOn hf.differentiableOn
    intro x hx
    rw [interior_Ici] at hx
    by_contra! hpos
    let U : Set ℝ := Ioi b ∩ (deriv f) ⁻¹' (Ioi 0)
    have hopen : IsOpen U := isOpen_Ioi.inter (isOpen_Ioi.preimage hc)
    have hne : U.Nonempty := ⟨x, hx, hpos⟩
    obtain ⟨v,hv⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hopen hne
    obtain ⟨hvb, hvg⟩ := hv
    have hv20 : 20 ≤ (v:ℝ) := le_trans (le_max_left _ _) hvb.le
    have hva : a ≤ (v:ℝ) := le_trans (le_max_right _ _) hvb.le
    obtain ⟨q,hl,hu,hs⟩ := hstep v hv20
    exact (not_lt_of_ge (barrier_slope hv20 hl hu hs (ha _ hva)).le) hvg
  obtain ⟨c, hc'⟩ := eventually_atTop.1 (h∞.eventually (eventually_gt_atTop (f b)))
  have hb : b ≤ max b c := le_max_left _ _
  exact (not_lt_of_ge (hd (le_refl b) hb hb)) (hc' _ (le_max_right _ _))

end
end DeletionProfile
```
