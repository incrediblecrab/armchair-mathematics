```lean
open Set MeasureTheory

abbrev RidgeXYZ := ℝ × (ℝ × ℝ)
abbrev RidgePlane := ℝ × ℝ
abbrev RidgeE2 := EuclideanSpace ℝ (Fin 2)

inductive RidgeDir where
  | edgeS
  | edgeW
  | tiltS (k : ℝ)
  | tiltW (k : ℝ)

def ridgePairE (p : ℝ × ℝ) : RidgeE2 :=
  WithLp.toLp 2 (MeasurableEquiv.finTwoArrow.symm p)

def ridgeV (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]
def ridgeFrameS (a b : ℝ) (z : RidgeE2) : Space := ridgeV (a*z 0) (b*z 0) (z 1)
def ridgeFrameW (a b : ℝ) (z : RidgeE2) : Space := ridgeV (a*z 1) (z 0) (b*z 1)
def ridgeFrameXY (z : RidgeE2) : Space := ridgeV (z 0) (z 1) 0

lemma ridgeV_inner (x y z X Y Z : ℝ) :
    inner ℝ (ridgeV x y z) (ridgeV X Y Z) = x*X+y*Y+z*Z := by
  simp [ridgeV, PiLp.inner_apply, Fin.sum_univ_succ, RCLike.inner_apply]
  ring

lemma ridgeFrameS_isometry (a b : ℝ) (h : a^2+b^2=1) :
    Isometry (ridgeFrameS a b) := by
  apply Isometry.of_dist_eq
  intro z y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp [Fin.sum_univ_succ, ridgeFrameS, ridgeV, Real.dist_eq, sq_abs]
  linear_combination (z 0-y 0)^2 * h

lemma ridgeFrameW_isometry (a b : ℝ) (h : a^2+b^2=1) :
    Isometry (ridgeFrameW a b) := by
  apply Isometry.of_dist_eq
  intro z y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp [Fin.sum_univ_succ, ridgeFrameW, ridgeV, Real.dist_eq, sq_abs]
  linear_combination (z 1-y 1)^2 * h

lemma ridgeFrameXY_isometry : Isometry ridgeFrameXY := by
  apply Isometry.of_dist_eq
  intro z y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  simp [ridgeFrameXY, ridgeV, Fin.sum_univ_succ, Real.dist_eq, sq_abs]

noncomputable def ridgeSlope (k : ℝ) := Real.sqrt 2 * k
noncomputable def ridgeUnit (k : ℝ) := (Real.sqrt (1+(ridgeSlope k)^2))⁻¹

lemma ridgeUnit_pos (k : ℝ) : 0 < ridgeUnit k := by unfold ridgeUnit; positivity

lemma ridgeUnit_sq (k : ℝ) : (1+(ridgeSlope k)^2)*(ridgeUnit k)^2 = 1 := by
  unfold ridgeUnit
  rw [inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]

noncomputable def RidgeDir.vec : RidgeDir → Space
  | .edgeS => ridgeV 0 1 0
  | .edgeW => ridgeV 0 0 1
  | .tiltS k => ridgeV 1 (ridgeSlope k) 0
  | .tiltW k => ridgeV 1 0 (ridgeSlope k)

noncomputable def RidgeDir.frame : RidgeDir → RidgeE2 → Space
  | .edgeS => ridgeFrameS 1 0
  | .edgeW => ridgeFrameXY
  | .tiltS k => ridgeFrameS (-(ridgeSlope k)*ridgeUnit k) (ridgeUnit k)
  | .tiltW k => ridgeFrameW (-(ridgeSlope k)*ridgeUnit k) (ridgeUnit k)

noncomputable def RidgeDir.scales : RidgeDir → ℝ × ℝ
  | .edgeS | .edgeW => (1, Real.sqrt 2)
  | .tiltS k => (Real.sqrt 2 * ridgeUnit k, Real.sqrt 2)
  | .tiltW k => (Real.sqrt 2, Real.sqrt 2 * ridgeUnit k)

noncomputable def RidgeDir.lift (d : RidgeDir) (p : RidgePlane) : Space :=
  d.frame (ridgePairE (d.scales.1*p.1,d.scales.2*p.2))

lemma RidgeDir.lift_perp (d : RidgeDir) (p : RidgePlane) :
    inner ℝ d.vec (d.lift p) = 0 := by
  cases d <;> simp only [RidgeDir.lift, RidgeDir.vec, RidgeDir.frame,
    ridgeFrameS, ridgeFrameW, ridgeFrameXY, ridgeV_inner] <;> ring

lemma RidgeDir.frame_isometry (d : RidgeDir) : Isometry d.frame := by
  have H (k : ℝ) : (-(ridgeSlope k)*ridgeUnit k)^2 + (ridgeUnit k)^2 = 1 := by
    linear_combination ridgeUnit_sq k
  cases d with
  | edgeS => exact ridgeFrameS_isometry 1 0 (by norm_num)
  | edgeW => exact ridgeFrameXY_isometry
  | tiltS k => exact ridgeFrameS_isometry _ _ (H k)
  | tiltW k => exact ridgeFrameW_isometry _ _ (H k)

lemma RidgeDir.scales_pos (d : RidgeDir) : 0 < d.scales.1 ∧ 0 < d.scales.2 := by
  cases d <;> simp only [RidgeDir.scales] <;> constructor <;>
    first | exact mul_pos (by positivity) (ridgeUnit_pos _) | positivity

noncomputable def RidgeDir.cost : RidgeDir → ℝ
  | .edgeS | .edgeW => (Real.sqrt 2)⁻¹
  | .tiltS k | .tiltW k => Real.sqrt (1+2*k^2)/2

lemma ridgeScaledCost (k : ℝ) :
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * ridgeUnit k)⁻¹ = Real.sqrt (1+2*k^2)/2 := by
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have he : (ridgeSlope k)^2 = 2*k^2 := by
    rw [ridgeSlope, mul_pow, h2]
  rw [ridgeUnit, he, mul_inv_rev, inv_inv]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  nlinarith only [congrArg (fun t : ℝ => t * Real.sqrt (1 + 2*k^2)) h2]

lemma RidgeDir.scale_cost (d : RidgeDir) :
    |d.scales.2⁻¹| * |d.scales.1⁻¹| = d.cost := by
  rw [abs_of_pos (inv_pos.mpr d.scales_pos.2), abs_of_pos (inv_pos.mpr d.scales_pos.1)]
  cases d with
  | edgeS | edgeW => simp [RidgeDir.scales,RidgeDir.cost]
  | tiltS k => exact ridgeScaledCost k
  | tiltW k => simpa only [RidgeDir.scales,RidgeDir.cost,mul_comm] using ridgeScaledCost k

def RidgeDir.admissible : RidgeDir → Prop
  | .edgeS | .edgeW => True
  | .tiltS k | .tiltW k => k^2 ≤ 1/2

lemma RidgeDir.cost_bound (d : RidgeDir) (h : d.admissible) :
    d.cost ≤ (Real.sqrt 2)⁻¹ := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have he : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  cases d with
  | edgeS | edgeW => exact le_rfl
  | tiltS k | tiltW k =>
    change k^2 ≤ 1/2 at h
    change Real.sqrt (1+2*k^2)/2 ≤ _
    rw [he]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by norm_num)
```
