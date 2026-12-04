```lean
namespace DeletionProfile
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

theorem feasible_mass {s v h H g : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hvs : v ≤ (21/20)*s) (hh : 19 ≤ h) (hH : 7 ≤ H) (hH' : H ≤ 9)
    (hg : 0 < g) (hg' : g ≤ 3/4) :
    0 < H*g*v^2/(h*s^2) ∧ H*g*v^2/(h*s^2) < 1/2 := by
  have hh' : 0 < h := by linarith
  have hHpos : 0 < H := by linarith
  refine ⟨by positivity, (div_lt_iff₀ (mul_pos hh' (sq_pos_of_pos hs))).mpr ?_⟩
  have ha := mul_le_mul hH' hg' hg.le (by norm_num : (0:ℝ) ≤ 9)
  have he := mul_self_le_mul_self hv.le hvs
  have hb := mul_le_mul ha (show v^2 ≤ ((21/20)*s)^2 by nlinarith only [he])
    (sq_nonneg v) (by norm_num : (0:ℝ) ≤ 9*(3/4))
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg s), sq_pos_of_pos hs]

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

#check antitoneOn_of_deriv_nonpos
#check StrictMonoOn.iterate_self
#check Filter.Tendsto.const_mul_atTop
#check Filter.Eventually.exists
#check HasDerivAt.prodMk
#check HasFDerivAt.comp_hasDerivAt
#check HasDerivAt.tendsto_slope
#check HasDerivAt.tendsto_slope_zero_right
#check HasDerivAt.fun_sum
#check HasDerivAt.sum
#check ge_of_tendsto
#check Rat.denseRange_cast
#check exists_rat_btwn
#check Filter.Tendsto.congr'
end
end DeletionProfile
```
