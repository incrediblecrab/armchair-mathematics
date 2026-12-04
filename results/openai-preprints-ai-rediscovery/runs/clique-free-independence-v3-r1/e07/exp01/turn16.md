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

theorem potential_upper_bound {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hc : Continuous (deriv f))
    (hstep : ∀ v : ℚ, 20 ≤ (v:ℝ) → ∃ q : ℝ,
      -2-(v:ℝ)/4 ≤ q ∧ q ≤ -3*(v:ℝ)/20 ∧
      -40*(v:ℝ) ≤ q*f v - (40*(v:ℝ)+1+q)*(v:ℝ)*deriv f v)
    {x : ℝ} (hx : 20 ≤ x) : f x ≤ max (800/3) (f 20) := by
  let M := max (800/3 : ℝ) (f 20)
  have hder : ∀ y : ℝ, 20 < y → M < f y → deriv f y ≤ 0 := by
    intro y hy hyf
    by_contra! hpos
    let U : Set ℝ := (Ioi 20 ∩ f ⁻¹' Ioi M) ∩ deriv f ⁻¹' Ioi 0
    have hopen : IsOpen U :=
      (isOpen_Ioi.inter (isOpen_Ioi.preimage hf.continuous)).inter (isOpen_Ioi.preimage hc)
    have hne : U.Nonempty := ⟨y, ⟨hy, hyf⟩, hpos⟩
    obtain ⟨v,hv⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hopen hne
    obtain ⟨⟨hv20, hvM⟩, hvd⟩ := hv
    obtain ⟨q,hl,hu,hs⟩ := hstep v hv20.le
    exact (not_lt_of_ge (barrier_slope hv20.le hl hu hs
      (lt_of_le_of_lt (le_max_left _ _) hvM)).le) hvd
  let S : Set ℝ := Icc 20 x ∩ f ⁻¹' Iic M
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage hf.continuous)
  have h20 : (20 : ℝ) ∈ S := ⟨⟨le_rfl,hx⟩, (le_max_right (800/3 : ℝ) (f 20))⟩
  obtain ⟨a, ha, hmax⟩ := hs.exists_isMaxOn ⟨20,h20⟩ continuous_id.continuousOn
  have hgood : ∀ y, a < y → y ≤ x → M < f y := by
    intro y hya hyx
    by_contra! hy
    have hyS : y ∈ S := ⟨⟨ha.1.1.trans hya.le, hyx⟩,hy⟩
    exact hya.not_ge (hmax hyS)
  have hanti : AntitoneOn f (Icc a x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf.continuous.continuousOn hf.differentiableOn
    intro y hy
    rw [interior_Icc] at hy
    exact hder y (lt_of_le_of_lt ha.1.1 hy.1) (hgood y hy.1 hy.2.le)
  exact (hanti ⟨le_rfl, ha.1.2⟩ ⟨ha.1.2, le_rfl⟩ ha.1.2).trans ha.2

end
end DeletionProfile
```
