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

def RidgeDir.quotient : RidgeDir → RidgeXYZ → RidgePlane
  | .edgeS, (x,_,w) => (x,w)
  | .edgeW, (x,s,_) => (x,s)
  | .tiltS k, (x,s,w) => (s-k*x,w)
  | .tiltW k, (x,s,w) => (s,w-k*x)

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

noncomputable def ridgePhysical (z : RidgeXYZ) : Space :=
  ridgeV z.1 (Real.sqrt 2*z.2.1) (Real.sqrt 2*z.2.2)

lemma RidgeDir.lift_perp (d : RidgeDir) (p : RidgePlane) :
    inner ℝ d.vec (d.lift p) = 0 := by
  cases d <;> unfold RidgeDir.vec RidgeDir.lift RidgeDir.frame <;>
    first | unfold ridgeFrameS | unfold ridgeFrameW | unfold ridgeFrameXY
  all_goals rw [ridgeV_inner]; ring

private lemma ridgeV_add_smul (x y z a b c t : ℝ) :
    ridgeV x y z + t • ridgeV a b c = ridgeV (x+t*a) (y+t*b) (z+t*c) := by
  ext i
  fin_cases i <;> rfl

private lemma ridgeMixedFiber (k x s : ℝ) :
    let d := ridgeSlope k
    let u := ridgeUnit k
    let q := Real.sqrt 2 * u * (s-k*x)
    u*q + (x-(-d*u*q))*d = Real.sqrt 2*s := by
  dsimp only
  have H := ridgeUnit_sq k
  unfold ridgeSlope at H ⊢
  linear_combination Real.sqrt 2*(s-k*x)*H

lemma RidgeDir.fiber (d : RidgeDir) (z : RidgeXYZ) :
    ∃ t : ℝ, ridgePhysical z = d.lift (d.quotient z) + t • d.vec := by
  obtain ⟨x,s,w⟩ := z
  cases d with
  | edgeS =>
    refine ⟨Real.sqrt 2*s, ?_⟩
    change ridgeV x (Real.sqrt 2*s) (Real.sqrt 2*w) =
      ridgeV (1*(1*x)) (0*(1*x)) (Real.sqrt 2*w) + _ • ridgeV 0 1 0
    rw [ridgeV_add_smul]
    simp
  | edgeW =>
    refine ⟨Real.sqrt 2*w, ?_⟩
    change ridgeV x (Real.sqrt 2*s) (Real.sqrt 2*w) =
      ridgeV (1*x) (Real.sqrt 2*s) 0 + _ • ridgeV 0 0 1
    rw [ridgeV_add_smul]
    simp
  | tiltS k =>
    let q := Real.sqrt 2 * ridgeUnit k * (s-k*x)
    let a := -(ridgeSlope k)*ridgeUnit k*q
    refine ⟨x-a, ?_⟩
    change ridgeV x (Real.sqrt 2*s) (Real.sqrt 2*w) =
      ridgeV a (ridgeUnit k*q) (Real.sqrt 2*w) + (x-a) • ridgeV 1 (ridgeSlope k) 0
    rw [ridgeV_add_smul, ridgeMixedFiber k x s]
    simp
  | tiltW k =>
    let q := Real.sqrt 2 * ridgeUnit k * (w-k*x)
    let a := -(ridgeSlope k)*ridgeUnit k*q
    refine ⟨x-a, ?_⟩
    change ridgeV x (Real.sqrt 2*s) (Real.sqrt 2*w) =
      ridgeV a (Real.sqrt 2*s) (ridgeUnit k*q) + (x-a) • ridgeV 1 0 (ridgeSlope k)
    rw [ridgeV_add_smul, ridgeMixedFiber k x w]
    simp
```
